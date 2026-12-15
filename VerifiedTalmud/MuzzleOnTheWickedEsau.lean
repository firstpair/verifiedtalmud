import VerifiedTalmud.Catalog
/-! 6a:19. Jacob prayed: do not grant the wicked Esau the desire of his heart. The first flag says the one desiring is wicked, the second that Jacob prayed against him; then the desire is not granted. Zemamo is read as a muzzle: do not remove the muzzle that restrains him. The first flag says the muzzle is removed, the second that he gathers strength; he breaks out only if both happen. -/
namespace Talmud.MuzzleOnTheWickedEsau
open Catalog

def words : List String := ["ואמר", "רבי", "יצחק", "מאי", "דכתיב", "(תהלים", "קמ,", "ט)", "אל", "תתן", "ה'", "מאויי", "רשע", "זממו", "אל", "תפק", "ירומו", "סלה", "אמר", "יעקב", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "אל", "תתן", "לעשו", "הרשע", "תאות", "לבו", "זממו", "אל", "תפק", "זו"]

abbrev desireGranted (wicked jacobPrayed : Bool) : Bool := !(wicked && jacobPrayed)
abbrev breaksOut (muzzleRemoved gathersStrength : Bool) : Bool := muzzleRemoved && gathersStrength

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "יצחק"]) else
  if p = «jacob» then decide ((words.drop 18).take 2 = ["אמר", "יעקב"]) else
  if p = «esau» then decide ((words.drop 27).take 2 = ["לעשו", "הרשע"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     (words.drop 25).take 6 = ["אל", "תתן", "לעשו", "הרשע", "תאות", "לבו"]) ∧
    (desireGranted true true = false ∧ desireGranted false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     (words.drop 13).take 3 = ["זממו", "אל", "תפק"]) ∧
    (breaksOut true true = true ∧ breaksOut false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.MuzzleOnTheWickedEsau
