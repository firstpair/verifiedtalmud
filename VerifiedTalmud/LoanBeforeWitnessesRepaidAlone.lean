import VerifiedTalmud.Catalog
/-! 6:1:8. A loan made before witnesses is repaid only before witnesses; the first flag marks a witnessed loan, the second witnessed repayment. Issy and Rebbi Avin are not named because the catalog cannot settle which Assi or Avin is meant. One who admitted the loan and then says he returned it is free, though the repayment was unwitnessed; one who denied the loan entirely is liable. The first flag marks denial, the second the claim of repayment. -/
namespace Talmud.LoanBeforeWitnessesRepaidAlone
open Catalog

def words : List String := ["מְנָה", "לִי", "בְיָדֶךָ.", "אֵין", "לְךָ", "בְיָדִי.", "אִסִּי", "אָמַר.", "הַמַּלְוֶה", "לַחֲבֵירוֹ", "בָעֵדִים", "לֹא", "יִפְרָעֶנּוּ", "אֶלָּא", "בָעֵדִים.", "אָמַר", "רִבִּי", "אָבִין.", "מִילְּתֵיהּ", "דְּאִסִּי", "הַמַּלְוֶה", "לַחֲבֵירוֹ", "בָעֵדִים", "לֹא", "יַחֲזִיר", "לוֹ", "אֶלָּא", "בָעֵדִים.", "מַתְנִיתָה", "פְלִיגָה", "עֲלוֹי.", "מְנָה", "לִי", "בְיָדֶךָ.", "אָמַר", "לוֹ", "הֵין.", "לְמָחָר", "אָמַר", "לוֹ.", "תְּנֵיהוּ", "לִי.", "נְתַתִּיו", "לָךְ.", "פָּטוּר.", "אֵין", "לָךְ", "בְיָדִי.", "חַיָיב."]

abbrev repaymentValid (loanWitnessed repaidWithWitnesses : Bool) := !loanWitnessed || repaidWithWitnesses
abbrev mishnahLiable (denied claimsReturned : Bool) := denied || !claimsReturned

theorem textualCase (r : Bool) :
    ((words.drop 8).take 6 = ["הַמַּלְוֶה", "לַחֲבֵירוֹ", "בָעֵדִים", "לֹא", "יִפְרָעֶנּוּ", "אֶלָּא"]) ∧
    (repaymentValid true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    ((words.drop 28).take 2 = ["מַתְנִיתָה", "פְלִיגָה"]) ∧
    (mishnahLiable false true = false ∧ mishnahLiable true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LoanBeforeWitnessesRepaidAlone
