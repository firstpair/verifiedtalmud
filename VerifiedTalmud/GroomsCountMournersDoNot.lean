import VerifiedTalmud.Catalog
/-! 8a:15. The first number counts the other men present and the second the grooms, who count toward the ten. Rabbi Yitzḥak, who reports Rabbi Yoḥanan, is not linked, since the catalog does not settle which Rabbi Yitzḥak this is. The first flag marks a mourner and the second presence at the gathering. Rav’s ruling, also given in Rabbi Yoḥanan’s name, excludes mourners. -/
namespace Talmud.GroomsCountMournersDoNot
open Catalog

def words : List String := ["א\"ר", "נחמן", "אמר", "רב", "חתנים", "מן", "המנין", "ואין", "אבלים", "מן", "המנין", "מיתיבי", "חתנים", "ואבלים", "מן", "המנין", "מתניתא", "קא", "רמית", "עליה", "דרב", "רב", "תנא", "הוא", "ופליג", "איתמר", "אמר", "ר'", "יצחק", "א\"ר", "יוחנן", "חתנים", "מן", "המנין", "ואין", "אבלים", "מן", "המנין", "מיתיבי", "חתנים", "ואבלים", "מן", "המנין"]

abbrev quorum (others grooms : Nat) : Nat := others + grooms
abbrev countsForMourners (isMourner present : Bool) := present && !isMourner

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 4 = ["א\"ר", "נחמן", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 1).take 4 = ["נחמן", "אמר", "רב", "חתנים"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 3 = ["א\"ר", "יוחנן", "חתנים"]) else
  false

theorem textualCase (o g : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 3 = ["חתנים", "מן", "המנין"]) ∧
    (o = 8 → g = 2 → quorum o g = 10) := by
  refine ⟨by decide, ?_⟩
  unfold quorum
  omega

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["ואין", "אבלים", "מן", "המנין"]) ∧
    (countsForMourners true p = false ∧ countsForMourners false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GroomsCountMournersDoNot
