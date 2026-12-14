import VerifiedTalmud.Catalog
/-! 3:9:15. The first flag says the witness is qualified; the second that his testimony would make the other party pay. The verse if he does not tell, he bears his sin speaks of one whose telling would oblige payment. Even if he told, the other party would not pay, so his silence costs nothing. -/
namespace Talmud.WitnessWhoMustTestify
open Catalog

def words : List String := ["בַּכְּשֵׁירִים", "וְלֹא", "בִפְסוּלִים.", "שֶׁנֶּאֱמַר", "אִם", "לֹא", "יַגִּיד", "וְנָשָׂא", "עֲווֹנוֹ.", "אֶת", "שֶׁמַּגִּיד", "וַחֲבֵירוֹ", "מְשַׁלֵּם", "מָמוֹן.", "יָצָא", "פָסוּל", "שֶׁאֲפִילוּ", "מַגִּיד", "אֵין", "חֲבֵירוֹ", "מְשַׁלֵּם", "מָמוֹן."]

abbrev liableForSilence (qualified testimonyObligatesPayment : Bool) := qualified && testimonyObligatesPayment

theorem textualCase (p : Bool) :
    ((words.drop 0).take 3 = ["בַּכְּשֵׁירִים", "וְלֹא", "בִפְסוּלִים."]) ∧
    (liableForSilence true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 8 = ["יָצָא", "פָסוּל", "שֶׁאֲפִילוּ", "מַגִּיד", "אֵין", "חֲבֵירוֹ", "מְשַׁלֵּם", "מָמוֹן."]) ∧
    (liableForSilence false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WitnessWhoMustTestify
