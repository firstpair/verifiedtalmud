import VerifiedTalmud.Catalog
/-! 21b:15. She tears it open. The flag marks blood collected inside. Rabbi Yoḥanan reports this in the name of Rabbi Shimon ben Yoḥai. It follows Sumkhos and is more lenient than all. Where it declares her pure, the comparison holds whatever another view says. -/
namespace Talmud.TornPieceWithBlood
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי", "המפלת", "חתיכה", "קורעה", "אם", "יש", "בה", "דם", "אגור", "טמאה", "ואם", "לאו", "טהורה", "כסומכוס", "וקילא", "מכולהו"]

abbrev impure (bloodInside : Bool) := bloodInside
abbrev lenientThan (thisImpure otherImpure : Bool) := !thisImpure || otherImpure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 3 = ["שמעון", "בן", "יוחי"]) else
  if p = «sumkhos» then decide ((words.drop 20).take 1 = ["כסומכוס"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 11).take 9 = ["אם", "יש", "בה", "דם", "אגור", "טמאה", "ואם", "לאו", "טהורה"]) ∧
    (impure b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 21).take 2 = ["וקילא", "מכולהו"]) ∧
    (lenientThan false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TornPieceWithBlood
