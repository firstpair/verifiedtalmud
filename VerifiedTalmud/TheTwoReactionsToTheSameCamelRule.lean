import VerifiedTalmud.Catalog
import VerifiedTalmud.YoungCamelUntilItCarries
/-! 122a:21. The aligned account identifies Reish Lakish and Rabbi Zeira from 122a:19–20. Both receive the same four-word criterion for the young camel, even though the second answer is repeated. Reish Lakish invites the respondent to sit opposite him. Rabbi Zeira challenges the repetition. The comparison concerns these exchanges alone. -/
namespace Talmud.TheTwoReactionsToTheSameCamelRule
open Catalog

def words : List String := ["תא", "חזי", "מה", "בין", "תקיפי", "ארעא", "דישראל", "לחסידי", "דבבל:"]

abbrev first1512 := Talmud.YoungCamelUntilItCarries.paragraph19
abbrev second1512 := Talmud.YoungCamelUntilItCarries.paragraph20
abbrev response1512 (speaker : Person) := if speaker = «rabbi-shimon-b-lakish» then some "invitation" else if speaker = «rav-zera» then some "rebuke" else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 3 = ["תקיפי", "ארעא", "דישראל"]) else
  if p = «rav-zera» then decide ((words.drop 7).take 2 = ["לחסידי", "דבבל:"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 0).take 9 = ["תא", "חזי", "מה", "בין", "תקיפי", "ארעא", "דישראל", "לחסידי", "דבבל:"]) ∧
    ((first1512.drop 17).take 4 = (second1512.drop 19).take 4 ∧ (first1512.drop 17).take 4 = ["כל","זמן","שלא","טענה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 5 = ["תקיפי", "ארעא", "דישראל", "לחסידי", "דבבל:"]) ∧
    ((first1512.drop 22).take 2 = ["תיב","לקבלי"] ∧ (second1512.drop 27).take 4 = ["חדא","הויא","לך","אמרת"] ∧ response1512 «rabbi-shimon-b-lakish» ≠ response1512 «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoReactionsToTheSameCamelRule
