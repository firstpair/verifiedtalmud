import VerifiedTalmud.Catalog
/-! 2:4:6. Rabbi Ḥaggai reports Rabbi Zeira’s question. With two signatures and only one verified, the unverified count is one. Adding the oral witness makes two potential sources of evidence, leaving admissibility unresolved. Rabbi Mana also asks about one written witness. The two signatures cannot both be counted as verified. Combining the raw signature count with the oral witness would overstate the first question’s evidence by one. -/
namespace Talmud.TwoSignaturesOneAuthenticated
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "אָמַר", "רִבִּי", "זְעִירָא", "בְעָא.", "עֵד", "אֶחָד", "בְּפֶה", "וְעֵד", "אֶחָד", "בִּשְׁטָר", "מָהוּ", "שֶׁיִּצְטָרְפוּ.", "עֵד", "אֶחָד", "בִּכְתָב", "כְּלוּם", "הוּא.", "לָכֵן", "צְרִיכָה.", "כְּשֶׁהָיוּ", "שְׁנַיִם.", "מָצְאוּ", "לְקַיֵים", "כְּתָב", "יָדוֹ", "שֶׁלָּרִאשׁוֹן", "וְלֹא", "מָצְאוּ", "לְקַיֵים", "כְּתָב", "יָדוֹ", "שֶׁלַּשֵּׁינִי.", "רִבִּי", "מָנָא", "בְעָא.", "עֵד", "אֶחָד", "בִּכְתָב", "מָהוּ", "לְזוֹקְקוֹ", "לִשְׁבוּעָה.", "עֵד", "אֶחָד", "בִּכְתָב", "כְּלוּם", "הוּא.", "לָכֵן", "צְרִיכָה.", "כְּשֶׁהָיוּ", "שְׁנַיִם", "מָצְאוּ", "לְקַיֵים", "כְּתָב", "יָדוֹ", "שֶׁלָּרִאשׁוֹן", "וְלֹא", "מָצְאוּ", "לְקַיֵים", "כְּתָב", "יָדוֹ", "שֶׁלַּשֵּׁינִי.", "כְּהָדָא.", "אֵין", "מְקַבְּלִין", "מִן", "הָעֵדִים", "אֶלָּא", "אִם", "כֵּן", "רָאוּ", "שְׁנֵיהֶן", "כְּאַחַת.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה", "אוֹמֵר.", "אֲפִילוּ", "רָאוּ", "זֶה", "אַחַר", "זֶה.", "רִבִּי", "יִרְמְיָה", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "בְּשֵׁם", "רַב.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "קָרְחָה", "בְעֵידֵי", "בְכוֹרָה", "וּבְעֵידֵי", "חֲזָקָה."]

def evidence (signed verified oral : Nat) := signed = 2 ∧ verified = 1 ∧ oral = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 0).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-mana-(ii)» then decide ((words.drop 34).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (s v o : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 6).take 8 = ["עֵד", "אֶחָד", "בְּפֶה", "וְעֵד", "אֶחָד", "בִּשְׁטָר", "מָהוּ", "שֶׁיִּצְטָרְפוּ."] ∧
     (words.drop 21).take 2 = ["כְּשֶׁהָיוּ", "שְׁנַיִם."] ∧
     (words.drop 23).take 11 = ["מָצְאוּ", "לְקַיֵים", "כְּתָב", "יָדוֹ", "שֶׁלָּרִאשׁוֹן", "וְלֹא", "מָצְאוּ", "לְקַיֵים", "כְּתָב", "יָדוֹ", "שֶׁלַּשֵּׁינִי."]) ∧
    (evidence s v o → s-v = 1 ∧ v+o = 2) := by
  refine ⟨by decide, ?_⟩
  unfold evidence
  omega

theorem consequence (s v o : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 34).take 9 = ["רִבִּי", "מָנָא", "בְעָא.", "עֵד", "אֶחָד", "בִּכְתָב", "מָהוּ", "לְזוֹקְקוֹ", "לִשְׁבוּעָה."] ∧
     (words.drop 50).take 2 = ["כְּשֶׁהָיוּ", "שְׁנַיִם"]) ∧
    (evidence s v o → s+o = (v+o)+1 ∧ v < s) := by
  refine ⟨by decide, ?_⟩
  unfold evidence
  omega

end Talmud.TwoSignaturesOneAuthenticated
