import VerifiedTalmud.Catalog
/-! 15b:11. Rabbi Meir: the offering renders the libations piggul only once they were consecrated in a service vessel. The first flag is that the libations were consecrated in a vessel; the second that there was piggul intent during the offering. If the intent concerned only the libations, the libations are piggul but the offering is not. The first flag is intent concerning the offering itself; the second that the intent concerned only the libations. -/
namespace Talmud.OfferingRendersLibationsPiggul
open Catalog

def words : List String := ["מתני׳", "הזבח", "מפגל", "את", "הנסכים", "משקדשו", "בכלי", "דברי", "ר\"מ", "הנסכים", "אינן", "מפגלים", "את", "הזבח", "כיצד", "השוחט", "את", "הזבח", "לאכול", "ממנו", "למחר", "הוא", "ונסכיו", "מפוגלין", "להקריב", "נסכיו", "למחר", "הנסכים", "מפוגלין", "הזבח", "אינו", "מפוגל:"]

abbrev libationsPiggul (consecrated intent : Bool) : Bool := consecrated && intent
abbrev offeringPiggul (intentOnOffering libationsOnly : Bool) : Bool := intentOnOffering && !libationsOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 8).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["הזבח", "מפגל", "את", "הנסכים", "משקדשו", "בכלי"]) ∧
    (libationsPiggul true true = true ∧ libationsPiggul false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 24).take 5 = ["להקריב", "נסכיו", "למחר", "הנסכים", "מפוגלין"]) ∧
    (offeringPiggul false l = false ∧ offeringPiggul true false = true ∧ offeringPiggul true true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.OfferingRendersLibationsPiggul
