import VerifiedTalmud.Catalog
/-! 6:1:3. The two flags indicate inclusion in the covenant. Compare requiring this of the agent alone with requiring it of both parties. On Zeira’s reading, changing the agent’s status affects eligibility exactly when the principal already qualifies. -/
namespace Talmud.ZeiraAgencyScope
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "רִבִּי", "יוֹסֵי", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "אַתֶּם", "גַּם", "אַתֶּם", "לְרַבּוֹת", "שְׁלוּחֲכֶם.", "מַה", "אַתֶּם", "בְּנֵי", "בְרִית", "אַף", "שְׁלוּחֲכֶם", "בְּנֵי", "בְרִית.", "אַתֶּם", "עוֹשִׂין", "שָׁלִיחַ", "וְאֵין", "הַגּוֹי", "עוֹשֶׂה", "שָׁלִיחַ.", "רִבִּי", "יָסָא", "סָבַר", "מֵימַר", "אֵין", "הַגּוֹי", "עוֹשֶׂה", "שָׁלִיחַ", "בְּיַד", "אַחֵר", "חֲבֵירוֹ", "הָא", "בְיִשְׂרָאֵל", "עוֹשֶׂה.", "אָמַר", "רִבִּי", "זְעִירָא", "וּמִינָהּ", "אַתֶּם", "עוֹשִׂין", "שָׁלִיחַ", "וְלֹא", "בְיִשְׂרָאֵל.", "וְדִכְוָותָהּ", "אֵין", "הַגּוֹי", "עוֹשֶׂה", "שָׁלִיחַ", "אֲפִילוּ", "בְיִשְׂרָאֵל.", "הָתִיב", "רַב", "הוֹשַׁעְיָה", "וְהָא", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "מַה", "אִם", "יִרְצֶה", "הַגּוֹי", "הַזֶּה", "שֶׁלֹּא", "לִתְרוֹם", "אֵינוֹ", "תוֹרֵם.", "אָמַר", "רִבִּי", "בָּא", "בְּמַאֲמִין", "עַל", "יָדָיו."]

abbrev limited (_principal agent : Bool) := agent
abbrev bilateral (principal agent : Bool) := principal && agent

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 8).take 1 = ["יַנַּאי"]) else
  false

theorem textualCase (p a : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 14).take 8 = ["מַה", "אַתֶּם", "בְּנֵי", "בְרִית", "אַף", "שְׁלוּחֲכֶם", "בְּנֵי", "בְרִית."] ∧
     (words.drop 40).take 3 = ["הָא", "בְיִשְׂרָאֵל", "עוֹשֶׂה."]) ∧
    (limited p a ≠ bilateral p a ↔ p = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 43).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא"] ∧
     (words.drop 52).take 7 = ["וְדִכְוָותָהּ", "אֵין", "הַגּוֹי", "עוֹשֶׂה", "שָׁלִיחַ", "אֲפִילוּ", "בְיִשְׂרָאֵל."]) ∧
    (bilateral p true ≠ bilateral p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ZeiraAgencyScope
