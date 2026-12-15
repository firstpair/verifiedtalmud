import VerifiedTalmud.Catalog
/-! 169b:15–16. The baraita: Rabbi (Yehuda HaNasi) says he is judged by the deed; Rabban Shimon ben Gamliel says by possession. In Rabbi’s generation the speaker is taken to be Rabban Shimon ben Gamliel (ii), his father. The flag marks Rabbi’s view. Rav Dimi says they disagree whether the letters (a deed) are acquired by transfer. The flags mark acquisition of letters by transfer and holding a deed. -/
namespace Talmud.DeedOrPossession
open Catalog

def paragraph15 : List String := ["ת\"ר", "הבא", "לידון", "בשטר", "ובחזקה", "נידון", "בשטר", "דברי", "רבי", "רשב\"ג", "אומר", "בחזקה"]
def paragraph16 : List String := ["במאי", "קמיפלגי", "כי", "אתא", "רב", "דימי", "אמר", "באותיות", "נקנות", "במסירה", "קא", "מיפלגי"]

def words : List String := paragraph15 ++ paragraph16
abbrev judgedBy (rabbisView : Bool) : String := if rabbisView then "deed" else "possession"
abbrev deedWins (lettersByTransfer hasDeed : Bool) : Bool := lettersByTransfer && hasDeed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 2 = ["דברי", "רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 9).take 1 = ["רשב\"ג"]) else
  if p = «rav-dimi» then decide ((words.drop 16).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 5).take 4 = ["נידון", "בשטר", "דברי", "רבי"]) ∧
    (judgedBy true = "deed" ∧ judgedBy false = "possession") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 19).take 5 = ["באותיות", "נקנות", "במסירה", "קא", "מיפלגי"]) ∧
    (deedWins true true = true ∧ deedWins false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DeedOrPossession
