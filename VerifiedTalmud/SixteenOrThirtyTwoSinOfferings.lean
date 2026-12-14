import VerifiedTalmud.Catalog
/-! 34a:12–13. Rabbi Ḥiyya counts sixteen sin-offerings for one act; two acts would give thirty-two. As Rabbi Eliezer’s count of each thrust is taken at the first thrust, Rabbi Ḥiyya counts only the first act. Rav Naḥman, who reports Rabba bar Avuha, is written by abbreviation and left unnamed. -/
namespace Talmud.SixteenOrThirtyTwoSinOfferings
open Catalog

def paragraph12 : List String := ["מפרישים", "אותן:", "והא", "אין", "אשה", "מתעברת", "בביאה", "ראשונה", "אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "שבעלו", "ושנו", "ואלא", "הא", "דתנא", "ר'", "חייא", "הרי", "כאן", "ט\"ז", "חטאות", "תלתין", "ותרתין", "הויין"]
def paragraph13 : List String := ["וליטעמיך", "לר'", "אליעזר", "דמחייב", "על", "כל", "כח", "וכח", "טובא", "הויין", "אלא", "דבכח", "ראשון", "קחשיב", "ה\"נ", "דביאה", "ראשונה", "קחשיב"]

def words : List String := paragraph12 ++ paragraph13
abbrev counted (perAct acts : Nat) : Nat := perAct * acts
abbrev actsCounted (firstOnly : Bool) (acts : Nat) : Nat := if firstOnly then 1 else acts

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 11).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 20).take 2 = ["חייא", "הרי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 30).take 2 = ["אליעזר", "דמחייב"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 3 = ["תלתין", "ותרתין", "הויין"]) ∧
    (counted 16 2 = 32 ∧ counted 16 1 = 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 4 = ["אלא", "דבכח", "ראשון", "קחשיב"]) ∧
    (counted 16 (actsCounted true 2) = 16 ∧ counted 16 (actsCounted false 2) = 32) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixteenOrThirtyTwoSinOfferings
