import VerifiedTalmud.Catalog
/-! 16b:3–5. Beit Shammai require two cloths for each act, Beit Hillel two for the whole night, since dissolving once is unlike dissolving twice. Rabbi Yehoshua sees Beit Shammai’s words as the more careful: for any number of acts their count is never smaller. -/
namespace Talmud.NightLongTestingCloths
open Catalog

def paragraph3 : List String := ["א\"ל", "ב\"ה", "אף", "לדבריכם", "ליחוש", "עד", "שהרוק", "בתוך", "הפה", "שמא", "נימוק", "והולך", "לו"]
def paragraph4 : List String := ["אמרו", "להם", "לפי", "שאינו", "דומה", "נימוק", "פעם", "אחת", "לנימוק", "שתי", "פעמים"]
def paragraph5 : List String := ["תניא", "א\"ר", "יהושע", "רואה", "אני", "את", "דברי", "ב\"ש", "אמרו", "לו", "תלמידיו", "רבי", "כמה", "הארכת", "עלינו", "אמר", "להם", "מוטב", "שאאריך", "עליכם", "בעוה\"ז", "כדי", "שיאריכו", "ימיכם", "לעוה\"ב"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev shammaiCloths (acts : Nat) : Nat := 2 * acts
abbrev hillelCloths (acts : Nat) : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 26).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 15).take 9 = ["לפי", "שאינו", "דומה", "נימוק", "פעם", "אחת", "לנימוק", "שתי", "פעמים"]) ∧
    (shammaiCloths 3 = 6 ∧ hillelCloths 3 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 4 = ["רואה", "אני", "את", "דברי"]) ∧
    (hillelCloths (n + 1) ≤ shammaiCloths (n + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold hillelCloths shammaiCloths
  omega

end Talmud.NightLongTestingCloths
