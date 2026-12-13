import VerifiedTalmud.Catalog
/-! 13b:9. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.SourceOfDisputedIntention
open Catalog

def words : List String := ["אמר", "ריב\"ל", "בעליה", "זו", "שמעתי", "שטבילת", "אצבע", "מפגלת", "תהי", "בה", "רשב\"ל", "כלום", "למדו", "פיגול", "אלא", "משלמים", "מה", "שלמים", "אין", "טבילת", "אצבע", "מפגלת", "בהן", "אף", "חטאת", "אין", "טבילת", "אצבע", "מפגלת", "בהן"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehoshua-b-levi» then atWords ["ריב\"ל"] else
  if p = «rabbi-shimon-b-lakish» then atWords ["רשב\"ל"] else
  []

theorem premise :
    witness «rabbi-yehoshua-b-levi» = [1] ∧
    witness «rabbi-shimon-b-lakish» = [10] ∧
    atWords ["בעליה", "זו", "שמעתי", "שטבילת", "אצבע", "מפגלת"] = [2] ∧
    atWords ["תהי", "בה", "רשב\"ל"] = [8] := by decide

theorem analysis :
    witness «rabbi-shimon-b-lakish» = [10] ∧
    atWords ["כלום", "למדו", "פיגול", "אלא", "משלמים"] = [11] ∧
    atWords ["מה", "שלמים", "אין", "טבילת", "אצבע", "מפגלת", "בהן", "אף", "חטאת", "אין", "טבילת", "אצבע", "מפגלת", "בהן"] = [16] := by decide

end Talmud.SourceOfDisputedIntention
