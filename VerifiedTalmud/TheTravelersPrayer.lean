import VerifiedTalmud.Catalog
/-! 29b:17. Lead me, direct my steps and support me to peace: three requests for peace before the request for rescue. It ends with the blessing “Who listens to prayer”. The flags mark that blessing and the journey. -/
namespace Talmud.TheTravelersPrayer
open Catalog

def words : List String := ["מאי", "תפלת", "הדרך", "יהי", "רצון", "מלפניך", "ה'", "אלהי", "שתוליכני", "לשלום", "ותצעידני", "לשלום", "ותסמכני", "לשלום", "ותצילני", "מכף", "כל", "אויב", "ואורב", "בדרך", "ותשלח", "ברכה", "במעשי", "ידי", "ותתנני", "לחן", "לחסד", "ולרחמים", "בעיניך", "ובעיני", "כל", "רואי", "בא\"י", "שומע", "תפלה"]

abbrev pleas (peace rescue : Nat) : Nat := peace + rescue
abbrev concludes (listens travel : Bool) : Bool := listens && travel

theorem textualCase (n : Nat) :
    ((words.drop 8).take 6 = ["שתוליכני", "לשלום", "ותצעידני", "לשלום", "ותסמכני", "לשלום"]) ∧
    (pleas 3 n = 3 + n) := by
  refine ⟨by decide, ?_⟩
  unfold pleas
  omega

theorem consequence (t : Bool) :
    ((words.drop 33).take 2 = ["שומע", "תפלה"]) ∧
    (concludes true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheTravelersPrayer
