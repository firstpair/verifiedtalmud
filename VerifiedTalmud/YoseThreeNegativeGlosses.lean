import VerifiedTalmud.Catalog
/-! 7:9:6. Count the repeated qualification in the response to the proposed cumulative reading. Each gloss follows its own pair of words. The three start positions are separated by four words each. -/
namespace Talmud.YoseThreeNegativeGlosses
open Catalog

def words : List String := ["מְנַיִין", "לָאוֹמֵר", "לוֹ.", "אֵלִי", "אַתָּה.", "רַב", "אָבוּן", "בְּשֵׁם", "רַבָּנִין", "דְּתַמָּן.", "וַיִּשְׁתַּחֲווּ", "לוֹ", "וַיִּזְבְּחוּ", "לוֹ", "וַיֹּאמְרוּ", "אֵלֶּה", "אֱלֹהֶיךָ", "יִשְׂרָאֵל", "וגו׳.", "מֵעַתָּה", "אֵינוֹ", "מִתְחַיֵיב", "עַד", "שֶׁיִּזְבַּח", "וִיקַטֵּר", "וָיֹאמַר.", "אָמַר", "רִבִּי", "יוֹסֵי.", "לֹא", "בָא", "הַכָּתוּב", "לְהַזְכִּיר", "אֶלָּא", "גְּנָיָין", "שֶׁלְּיִשְׂרָאֵל.", "וַיִּשְׁתַּחֲווּ", "לוֹ", "לֹא", "לַגָּבוֹהַּ.", "וַיִּזְבְּחוּ", "לוֹ", "לֹא", "לַגָּבוֹהַּ.", "וַיֹּאמְרוּ", "לוֹ.", "לֹא", "לַגָּבוֹהַּ.", "מַאי", "כְדוֹן.", "נֶאֱמַר", "כָּאן", "אֲמִירָה", "וְנֶאֶמְרָה", "אֲמִירָה", "בַּמֵּסִית.", "מָה", "אֲמִירָה", "הָאֲמוּרָה", "בַמֵּסִית", "עָשָׂה", "בָהּ", "אֲמִירָה", "כְמַעֲשֶׂה.", "אַף", "אֲמִירָה", "הָאֲמוּרָה", "כָאן", "נַעֲשֶׂה", "בָהּ", "אֲמִירָה", "כְמַעֲשֶׂה."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 38).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 28).take 1 = ["יוֹסֵי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 26).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."] ∧
     (words.drop 36).take 4 = ["וַיִּשְׁתַּחֲווּ", "לוֹ", "לֹא", "לַגָּבוֹהַּ."] ∧
     (words.drop 40).take 4 = ["וַיִּזְבְּחוּ", "לוֹ", "לֹא", "לַגָּבוֹהַּ."] ∧
     (words.drop 44).take 4 = ["וַיֹּאמְרוּ", "לוֹ.", "לֹא", "לַגָּבוֹהַּ."]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 44).take 4 = ["וַיֹּאמְרוּ", "לוֹ.", "לֹא", "לַגָּבוֹהַּ."] ∧
     (words.drop 50).take 3 = ["נֶאֱמַר", "כָּאן", "אֲמִירָה"]) ∧
    (hits = [36+2, 36+6, 36+10]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YoseThreeNegativeGlosses
