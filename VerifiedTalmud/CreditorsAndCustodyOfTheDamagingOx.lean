import VerifiedTalmud.Catalog
/-! 36b:2–3. Under Rava’s custodial explanation restrict the calculation to the amount exposed to the later loss. Pay at most the available security. Express the objection without deciding whether the previous claimant or the owner receives the balance. -/
namespace Talmud.CreditorsAndCustodyOfTheDamagingOx
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "לעולם", "כר'", "ישמעאל", "דאמר", "בעלי", "חובות", "נינהו", "ודקשיא", "לך", "אחרון", "אחרון", "נשכר", "ראשון", "ראשון", "נשכר", "מבעי", "ליה", "הב\"ע", "כגון", "שתפסו", "ניזק", "לגבות", "הימנו", "ונעשה", "עליו", "כשומר", "שכר", "לנזקין"]
def paragraph3 : List String := ["אי", "הכי", "יש", "בו", "מותר", "יחזיר", "לשלפניו", "יחזיר", "לבעלים", "מבעי", "ליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev remaining (security latest : Nat) := security - latest
abbrev applied (security latest : Nat) := min security latest

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["כר'", "ישמעאל"]) else
  false

theorem textualCase (s l : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבא", "לעולם", "כר'", "ישמעאל"] ∧
     (words.drop 20).take 10 = ["כגון", "שתפסו", "ניזק", "לגבות", "הימנו", "ונעשה", "עליו", "כשומר", "שכר", "לנזקין"]) ∧
    (applied s l + remaining s l = s) := by
  refine ⟨by decide, ?_⟩
  unfold applied remaining; omega

theorem consequence (s l : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 30).take 11 = ["אי", "הכי", "יש", "בו", "מותר", "יחזיר", "לשלפניו", "יחזיר", "לבעלים", "מבעי", "ליה"]) ∧
    (0 < remaining s l ↔ l < s) := by
  refine ⟨by decide, ?_⟩
  unfold remaining; omega

end Talmud.CreditorsAndCustodyOfTheDamagingOx
