import VerifiedTalmud.Catalog
/-! 20b:16, 20b:19, 20b:21–22. In Rabbi Elazar’s reconciliation for Rabbi Yehoshua, represent Abaye’s answer to Rava by a single threshold. The loss of wood can fall short while lost ordinary produce qualifies exactly when the latter loss is larger. Shmuel reports Rabbi Ḥiyya’s comparison per log. At the two quoted rates the premium for sprinkling fragrant wine equals the whole drinking value. The answer distinguishes new wine. Model a repellent container as preventing accidental use while spoiling fragrance. Lamp fuel needs no fragrance. Aging the wine requires preserving that use throughout storage. -/
namespace Talmud.LossAndUsableSalvage
open Catalog

def paragraph16 : List String := ["ומשני", "שאני", "התם", "דאיכא", "הפסד", "חולין"]
def paragraph19 : List String := ["מ\"ש", "שמן", "דראוי", "להדליק", "יין", "נמי", "ראוי", "לזילוף"]
def paragraph21 : List String := ["והא", "ראוי", "לישנו", "אתי", "ביה", "לידי", "תקלה", "שמן", "נמי", "אתי", "ביה", "לידי", "תקלה"]
def paragraph22 : List String := ["דרמי", "ליה", "בכלי", "מאוס", "יין", "נמי", "רמי", "ליה", "בכלי", "מאוס", "לזילוף", "קא", "בעי", "ליה", "בכלי", "מאוס", "רמי", "ליה"]
def context20bp12 : List String := ["ר'", "אלעזר", "רמי", "תרומה", "אתרומה", "ומשני", "מי", "אמר", "ר'", "יהושע", "גרמא", "אין", "בידים", "לא"]
def context20bp15 : List String := ["ר'", "יהושע", "אומר", "יטמאנה", "ביד"]
def context20bp17 : List String := ["מתקיף", "לה", "רבא", "מתני'", "נמי", "איכא", "הפסד", "עצים", "א\"ל", "אביי", "להפסד", "מרובה", "חששו", "להפסד", "מועט", "לא", "חששו"]
def context20bp20 : List String := ["וכ\"ת", "זילוף", "לאו", "מילתא", "היא", "והאמר", "שמואל", "משום", "ר'", "חייא", "שותין", "מלוג", "בסלע", "ומזלפין", "מלוג", "בשתים", "בחדש"]
def words : List String := paragraph16 ++ paragraph19 ++ paragraph21 ++ paragraph22

def keepUse (fragrance clean : Bool) := !fragrance || clean
def safeStorage (clean : Bool) := !clean

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context20bp12.drop 1).take 2 = ["אלעזר", "רמי"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context20bp15.drop 1).take 4 = ["יהושע", "אומר", "יטמאנה", "ביד"]) else
  if p = «rava» then decide ((context20bp17.drop 0).take 3 = ["מתקיף", "לה", "רבא"]) else
  if p = «abaye» then decide ((context20bp17.drop 9).take 4 = ["אביי", "להפסד", "מרובה", "חששו"]) else
  if p = «shmuel-(amora)» then decide ((context20bp20.drop 5).take 2 = ["והאמר", "שמואל"]) else
  if p = «rabbi-chiyya» then decide ((context20bp20.drop 9).take 7 = ["חייא", "שותין", "מלוג", "בסלע", "ומזלפין", "מלוג", "בשתים"]) else
  false

theorem threshold (wood produce : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 5 = ["שאני", "התם", "דאיכא", "הפסד", "חולין"]) ∧
    ((∃ bound, wood < bound ∧ bound ≤ produce) ↔ wood < produce) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨b,h,g⟩
    omega
  · intro h
    exact ⟨produce,h,Nat.le_refl _⟩

theorem fragrance (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (context20bp20.drop 16).take 1 = ["בחדש"] ∧
     (words.drop 10).take 4 = ["יין", "נמי", "ראוי", "לזילוף"]) ∧
    (2*n - n = n ∧ (n < 2*n ↔ 0 < n)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem storage (f c : Bool) :
    ((words.drop 14).take 7 = ["והא", "ראוי", "לישנו", "אתי", "ביה", "לידי", "תקלה"] ∧
     (words.drop 37).take 8 = ["לזילוף", "קא", "בעי", "ליה", "בכלי", "מאוס", "רמי", "ליה"]) ∧
    ((safeStorage c && keepUse f c) = true ↔ c = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

end Talmud.LossAndUsableSalvage
