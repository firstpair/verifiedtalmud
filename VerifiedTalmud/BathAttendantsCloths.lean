import VerifiedTalmud.Catalog
/-! 20a:8–9. Neither black, lest he be like a mourner among grooms, nor white, lest he be like a groom among mourners. Worn as a garment the cloth is not black (Rabbi Yannai); spread on a table it is (Rabbi Yoḥanan). -/
namespace Talmud.BathAttendantsCloths
open Catalog

def paragraph8 : List String := ["רבי", "יוחנן", "אמר", "אלו", "כלים", "האוליירין", "הבאים", "ממדינת", "הים", "למימרא", "דאוכמי", "נינהו", "והאמר", "להו", "רבי", "ינאי", "לבניו", "בני", "אל", "תקברוני", "לא", "בכלים", "שחורים", "ולא", "בכלים", "לבנים", "שחורים", "שמא", "אזכה", "ואהיה", "כאבל", "בין", "החתנים", "לבנים", "שמא", "לא", "אזכה", "ואהיה", "כחתן", "בין", "האבלים", "אלא", "בכלים", "האוליירין", "הבאים", "ממדינת", "הים"]
def paragraph9 : List String := ["אלמא", "לאו", "אוכמי", "נינהו", "לא", "קשיא", "הא", "בגלימא", "הא", "בפתורא"]

def words : List String := paragraph8 ++ paragraph9
abbrev buryIn (black white : Bool) := !black && !white
abbrev looksBlack (isCloak isSpread : Bool) := isSpread && !isCloak

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 15).take 1 = ["ינאי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 17).take 9 = ["בני", "אל", "תקברוני", "לא", "בכלים", "שחורים", "ולא", "בכלים", "לבנים"]) ∧
    (buryIn false false = true ∧ buryIn b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 51).take 6 = ["לא", "קשיא", "הא", "בגלימא", "הא", "בפתורא"]) ∧
    (looksBlack true s = false ∧ looksBlack false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BathAttendantsCloths
