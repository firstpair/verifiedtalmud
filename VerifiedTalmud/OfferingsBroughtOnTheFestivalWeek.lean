import VerifiedTalmud.Catalog
/-! 14b:9–10. The first flag says the offering is a vow or freewill offering, the second that it is an obligation of the festival. Rav Dimi reports Rabbi Yoḥanan citing Rabbi Shimon ben Yehotzadak that the verse speaks of festival obligations. It teaches that vows and freewill offerings are also brought on the intermediate days, whether or not they are festival obligations. -/
namespace Talmud.OfferingsBroughtOnTheFestivalWeek
open Catalog

def paragraph9 : List String := ["כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "משום", "ר\"ש", "בן", "יהוצדק", "(במדבר", "כט,", "לט)", "אלה", "תעשו", "לה'", "במועדיכם", "אלו", "חובות", "הבאות", "חובה", "ברגל"]
def paragraph10 : List String := ["לבד", "מנדריכם", "ונדבותיכם", "לימד", "על", "נדרים", "ונדבות", "שקרבין", "בחולו", "של", "מועד"]

def words : List String := paragraph9 ++ paragraph10
abbrev offeredOnChol (vowed festivalDuty : Bool) : Bool := vowed || festivalDuty

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["יוחנן", "משום"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 7).take 3 = ["ר\"ש", "בן", "יהוצדק"]) else
  false

theorem textualCase  :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 17).take 5 = ["אלו", "חובות", "הבאות", "חובה", "ברגל"]) ∧
    (offeredOnChol false true = true ∧ offeredOnChol false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 25).take 8 = ["לימד", "על", "נדרים", "ונדבות", "שקרבין", "בחולו", "של", "מועד"]) ∧
    (offeredOnChol true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OfferingsBroughtOnTheFestivalWeek
