import VerifiedTalmud.Catalog
/-! 63a:28. Reish Lakish’s teaching, in one version through Rabbi Abba; flags: the dog is vicious, it is raised inside the home. Plain Rav Kahana and Rav Asi, also cited as transmitters, are left unnamed. Three versions: Rav Kahana, Rav Asi or Rabbi Abba, all ending in Reish Lakish; a dog kept outside the home is not covered. -/
namespace Talmud.EvilDogWithholdsKindness
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "אמר", "רבי", "שמעון", "בן", "לקיש", "ואמרי", "לה", "אמר", "רב", "אסי", "אמר", "(ריש", "לקיש)", "ואמרי", "לה", "אמר", "רבי", "אבא", "אמר", "רבי", "שמעון", "בן", "לקיש", "כל", "המגדל", "כלב", "רע", "בתוך", "ביתו", "מונע", "חסד", "מתוך", "ביתו", "שנאמר", "(איוב", "ו,", "יד)", "למס"]

abbrev withholds (evilDog insideHome : Bool) : Bool := evilDog && insideHome
abbrev versions : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 4 = ["רבי", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-abba» then decide ((words.drop 19).take 2 = ["רבי", "אבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 26).take 10 = ["כל", "המגדל", "כלב", "רע", "בתוך", "ביתו", "מונע", "חסד", "מתוך", "ביתו"]) ∧
    (withholds a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 16).take 5 = ["ואמרי", "לה", "אמר", "רבי", "אבא"]) ∧
    (versions = 3 ∧ withholds true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvilDogWithholdsKindness
