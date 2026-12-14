import VerifiedTalmud.Catalog
/-! 2:1:20. The flags mark an interruption in the middle of a section and in the middle of a verse. The question is whether either place allows it; the rule is modelled as permitting either. The flags mark that the speech is in the words of Shema and that the verse grants permission. Rebbi Jeremiah gestured and Rebbi Jonah spoke; Rebbi Ḥuna, citing Rav Joseph (not named here), reads “in them” as authority to speak. -/
namespace Talmud.GesturingAndSpeakingInTheShema
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "בְּאֶמְצַע", "הַפָּרָשָׁה", "וַאֲפִילוּ", "בְאֶמְצַע", "הַפָּסוּק.", "רִבִּי", "יִרְמְיָה", "מְדַמֵּי.", "רִבִּי", "יוֹנָה", "מִשְׁתָּעֵי.", "רִבִּי", "חוּנָה", "רַב", "יוֹסֵף", "וְדִבַּרְתָּ", "בָּם", "מִיכַּן", "שֶׁיֵּשׁ", "לְךָ", "רְשׁוּת", "לְדַבֵּר", "בָּם."]

abbrev mayInterrupt (midSection midVerse : Bool) : Bool := midSection || midVerse
abbrev authorized (inThem permitted : Bool) : Bool := inThem && permitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 7).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yonah» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «rebbi-huna» then decide ((words.drop 13).take 2 = ["רִבִּי", "חוּנָה"]) else
  false

theorem textualCase (s v : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 0).take 6 = ["עַד", "כְּדוֹן", "בְּאֶמְצַע", "הַפָּרָשָׁה", "וַאֲפִילוּ", "בְאֶמְצַע"]) ∧
    (mayInterrupt s v = true ↔ s = true ∨ v = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

theorem consequence (i p : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yonah» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 17).take 7 = ["וְדִבַּרְתָּ", "בָּם", "מִיכַּן", "שֶׁיֵּשׁ", "לְךָ", "רְשׁוּת", "לְדַבֵּר"]) ∧
    (authorized i p = true ↔ i = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.GesturingAndSpeakingInTheShema
