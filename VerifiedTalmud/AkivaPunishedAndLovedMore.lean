import VerifiedTalmud.Catalog
/-! 16b:7. The flags mark being rebuked and being a scoffer. Akiva, a wise man, loved him all the more. The Hebrew names the master before whom he complained only in parentheses (“Shimon son of Rabbi”). Proverbs 9:8: a scoffer hates his rebuker, a wise man loves him; and with no rebuke there is nothing to love. -/
namespace Talmud.AkivaPunishedAndLovedMore
open Catalog

def words : List String := ["ואמר", "רבי", "יוחנן", "בן", "נורי", "מעיד", "אני", "עלי", "שמים", "וארץ", "שהרבה", "פעמים", "לקה", "עקיבא", "על", "ידי", "שהייתי", "קובל", "עליו", "לפני", "רבן", "(שמעון", "ברבי)", "וכל", "שכן", "שהוספתי", "בו", "אהבה", "לקיים", "מה", "שנאמר", "(משלי", "ט,", "ח)", "אל", "תוכח", "לץ", "פן", "ישנאך", "הוכח", "לחכם", "ויאהבך"]

abbrev lovesRebuker (rebuked scoffer : Bool) := rebuked && !scoffer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 1).take 4 = ["רבי", "יוחנן", "בן", "נורי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 12).take 2 = ["לקה", "עקיבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 5 = ["וכל", "שכן", "שהוספתי", "בו", "אהבה"]) ∧
    (lovesRebuker true s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 34).take 8 = ["אל", "תוכח", "לץ", "פן", "ישנאך", "הוכח", "לחכם", "ויאהבך"]) ∧
    (lovesRebuker true true = false ∧ lovesRebuker false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaPunishedAndLovedMore
