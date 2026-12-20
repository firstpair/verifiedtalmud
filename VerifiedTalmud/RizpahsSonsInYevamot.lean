import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.RizpahsSonsInSanhedrin
import VerifiedTalmud.TheHareInTheBabylonianList
/-! 79a:4. Compare the two sons named after Rizpah daughter of Aiah in Sanhedrin 19b and Yevamot 79a. The second letter of the first name changes. The conjunction and the second name are identical. Restrict the comparison to the phrase ending in the epithet. Removing “son of Barzillai” reproduces the shorter Sanhedrin wording exactly. The question of the children’s parentage is separate. Take the two and five named in the question as a cohort of seven. Assume each falls into exactly one of the two stated classes. The count of either class then fixes the other. -/
namespace Talmud.RizpahsSonsInYevamot
open Catalog

def words : List String := ["(שמואל", "ב", "כא,", "ח)", "ויקח", "המלך", "את", "שני", "בני", "רצפה", "בת", "איה", "אשר", "ילדה", "לשאול", "את", "ארמוני", "ואת", "מפיבושת", "ואת", "חמשת", "בני", "מיכל", "בת", "שאול", "אשר", "ילדה", "לעדריאל", "בן", "ברזילי", "המחולתי", "מאי", "שנא", "הני", "אמר", "רב", "הונא", "העבירום", "לפני", "ארון", "כל", "שארון", "קולטו", "למיתה", "כל", "שאין", "ארון", "קולטו", "לחיים"]


def firstName := TheHareInTheBabylonianList.letters ((words.drop 16).take 1)
def parallelName := TheHareInTheBabylonianList.letters RizpahsSonsInSanhedrin.firstToken
def extended := (words.drop 27).take 4
def selected (caught : Nat) := (caught,7-caught)

def inPassage (p : Person) : Bool :=
  if p = «rizpah-the-daughter-of-aiyah» then decide ((words.drop 9).take 1 = ["רצפה"]) else
  if p = «aiah-father-of-rizpah» then decide ((words.drop 10).take 2 = ["בת", "איה"]) else
  if p = «armoni-son-of-saul» then decide ((words.drop 16).take 1 = ["ארמוני"]) else
  if p = «mefiboshet-son-of-saul» then decide ((words.drop 18).take 1 = ["מפיבושת"]) else
  if p = «mikhal» then decide ((words.drop 20).take 3 = ["חמשת", "בני", "מיכל"]) else
  if p = «adriel» then decide ((words.drop 27).take 1 = ["לעדריאל"]) else
  if p = «barzillai-the-meholathite» then decide ((words.drop 28).take 3 = ["בן", "ברזילי", "המחולתי"]) else
  if p = «king-saul» then decide ((words.drop 14).take 1 = ["לשאול"]) else
  if p = «rav-huna» then decide ((words.drop 35).take 2 = ["רב", "הונא"]) else
  false

theorem oneLetter :
    (inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     inPassage «aiah-father-of-rizpah» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «armoni-son-of-saul» = true ∧
     inPassage «mefiboshet-son-of-saul» = true ∧
     (words.drop 7).take 12 = ["שני", "בני", "רצפה", "בת", "איה", "אשר", "ילדה", "לשאול", "את", "ארמוני", "ואת", "מפיבושת"]) ∧
    (firstName.take 1 = parallelName.take 1 ∧ firstName[1]? = some 'ר' ∧ parallelName[1]? = some 'ד' ∧ firstName.drop 2 = parallelName.drop 2 ∧ (words.drop 17).take 2 = RizpahsSonsInSanhedrin.brothers.drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem theExtraPatronymic :
    (inPassage «mikhal» = true ∧
     inPassage «adriel» = true ∧
     inPassage «barzillai-the-meholathite» = true ∧
     (words.drop 20).take 11 = ["חמשת", "בני", "מיכל", "בת", "שאול", "אשר", "ילדה", "לעדריאל", "בן", "ברזילי", "המחולתי"]) ∧
    (extended.take 1 ++ extended.drop 3 = RizpahsSonsInSanhedrin.paternal ∧ (extended.drop 1).take 2 = ["בן","ברזילי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem selectionRule (k : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rizpah-the-daughter-of-aiyah» = true ∧
     inPassage «mikhal» = true ∧
     (words.drop 7).take 3 = ["שני", "בני", "רצפה"] ∧
     (words.drop 20).take 3 = ["חמשת", "בני", "מיכל"] ∧
     (words.drop 34).take 15 = ["אמר", "רב", "הונא", "העבירום", "לפני", "ארון", "כל", "שארון", "קולטו", "למיתה", "כל", "שאין", "ארון", "קולטו", "לחיים"]) ∧
    (k ≤ 7 → (selected k).1 + (selected k).2 = 2+5 ∧ ((selected k).2 = 0 ↔ k = 7)) := by
  refine ⟨by decide, ?_⟩
  simp [selected] <;> omega

end Talmud.RizpahsSonsInYevamot
