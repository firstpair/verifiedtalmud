import VerifiedTalmud.Catalog
/-! 28a:12. The first flag marks a blemish shown to an expert before slaughter, the second Rabbi Yehuda’s view. Rabbi Yehuda (bar Il’ai) permits it; Rabbi Meir forbids it because it was slaughtered without an expert. The animal is buried and the non-expert pays from his own property. -/
namespace Talmud.FirstbornSlaughteredBeforeTheExpertSawIt
open Catalog

def words : List String := ["מתני׳", "השוחט", "את", "הבכור", "ומראה", "את", "מומו", "ר'", "יהודה", "מתיר", "רבי", "מאיר", "אומר", "הואיל", "ונשחט", "שלא", "ע\"פ", "מומחה", "אסור", "מי", "שאינו", "מומחה", "ורואה", "את", "הבכור", "ונשחט", "על", "פיו", "הרי", "זה", "יקבר", "וישלם", "מביתו:"]

abbrev permitted (shownBefore yehudaView : Bool) : Bool := shownBefore || yehudaView
abbrev buryAndPay (expert slaughteredOnHisWord : Bool) : Bool := !expert && slaughteredOnHisWord

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["ר'", "יהודה", "מתיר"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 3 = ["רבי", "מאיר", "אומר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 9 = ["השוחט", "את", "הבכור", "ומראה", "את", "מומו", "ר'", "יהודה", "מתיר"]) ∧
    (permitted false true = true ∧ permitted false false = false ∧ permitted true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 14 = ["מי", "שאינו", "מומחה", "ורואה", "את", "הבכור", "ונשחט", "על", "פיו", "הרי", "זה", "יקבר", "וישלם", "מביתו:"]) ∧
    (buryAndPay false true = true ∧ buryAndPay true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FirstbornSlaughteredBeforeTheExpertSawIt
