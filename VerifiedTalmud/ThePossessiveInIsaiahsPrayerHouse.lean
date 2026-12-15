import VerifiedTalmud.Catalog
/-! 7a:1–2. Rabbi Yoḥanan transmits Rabbi Yosei’s inference from the divine speaker’s first-person possessive in Isaiah. Represent two possible contents. The grammatical inference supports an act of prayer while leaving the next question open. -/
namespace Talmud.ThePossessiveInIsaiahsPrayerHouse
open Catalog

def paragraph1 : List String := ["א\"ר", "יוחנן", "משום", "ר'", "יוסי", "מנין", "שהקב\"ה", "מתפלל", "שנאמר", "(ישעיהו", "נו,", "ז)", "והביאותים", "אל", "הר", "קדשי", "ושמחתים", "בבית", "תפלתי", "תפלתם", "לא", "נאמר", "אלא", "תפלתי", "מכאן", "שהקב\"ה", "מתפלל."]
def paragraph2 : List String := ["מאי", "מצלי"]

def words : List String := paragraph1 ++ paragraph2
inductive Possessor where | speaker | people deriving DecidableEq
open Possessor
abbrev warrants (reading : Possessor) := reading = speaker
abbrev compatible (reading : Possessor) (_content : Bool) := warrants reading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["ר'", "יוסי"]) else
  if p = «isaiah» then decide ((words.drop 9).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 5 = ["א\"ר", "יוחנן", "משום", "ר'", "יוסי"] ∧
     (words.drop 9).take 3 = ["(ישעיהו", "נו,", "ז)"] ∧
     (words.drop 19).take 5 = ["תפלתם", "לא", "נאמר", "אלא", "תפלתי"]) ∧
    (warrants speaker ∧ ¬ warrants people) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 24).take 3 = ["מכאן", "שהקב\"ה", "מתפלל."] ∧
     (words.drop 27).take 2 = ["מאי", "מצלי"]) ∧
    ((∀ c : Bool, compatible speaker c) ∧ ¬ compatible people true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThePossessiveInIsaiahsPrayerHouse
