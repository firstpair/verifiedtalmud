import VerifiedTalmud.Catalog
/-! 3:5:2. The flag marks feeding the cracked dough to a dog rather than eating it. Rav Huna in the name of Rav permits only feeding it to one’s dog. Every crack on top has several below; the model takes several as at least two, so one crack above means at least two below. -/
namespace Talmud.CrackedDoughFedToTheDog
open Catalog

def words : List String := ["הלכה:", "רַב", "הוּנָא", "בְשֵׁם", "רַב.", "מוּתָּר", "לְהַאֲכִילוֹ", "[לְכַלְבּוֹ.]", "תַּנֵּי", "בַּר", "קַפָּרָא.", "אֵין", "לָךְ", "סֶדֶק", "מִלְּמַעֲלָן", "שֶׁאֵין", "תַּחְתָּיו", "כַּמָּה", "סְדָקִין."]

abbrev cracksBelow (cracksAbove : Nat) : Nat := 2 * cracksAbove
abbrev mayFeedDog (toDog : Bool) : Bool := toDog

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רַב", "הוּנָא"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רַב"]) else
  if p = «bar-kappara» then decide ((words.drop 9).take 2 = ["בַּר", "קַפָּרָא."]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 5).take 2 = ["מוּתָּר", "לְהַאֲכִילוֹ"]) ∧
    (mayFeedDog true = true ∧ mayFeedDog false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 11).take 8 = ["אֵין", "לָךְ", "סֶדֶק", "מִלְּמַעֲלָן", "שֶׁאֵין", "תַּחְתָּיו", "כַּמָּה", "סְדָקִין."]) ∧
    (1 < cracksBelow 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrackedDoughFedToTheDog
