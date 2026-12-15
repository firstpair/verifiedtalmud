import VerifiedTalmud.Catalog
/-! 13a:22. Read the two words for foul discharge as one item between sweat and liquid excrement. Leave the proposed disagreement hypothetical. Count three in the first group and then tears and wound blood. The excerpt ends before assigning the latter pair a status. -/
namespace Talmud.TheFirstThreeOfNineLiquids
open Catalog

def words : List String := ["וכי", "תימא", "רבא", "לא", "סבר", "לה", "כר'", "יוחנן", "והתניא", "נמצאת", "אתה", "אומר", "תשעה", "משקין", "בזוב", "הזיעה", "וליחה", "סרוחה", "וריעי", "טהורין", "מכולם", "דמעת", "עינו", "ודם", "מגפתו"]

abbrev cleanGroup := (words.drop 15).take 4
abbrev remaining (total classified : Nat) := total - classified

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["כר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["וכי", "תימא", "רבא", "לא", "סבר", "לה", "כר'", "יוחנן"] ∧
     (words.drop 15).take 6 = ["הזיעה", "וליחה", "סרוחה", "וריעי", "טהורין", "מכולם"]) ∧
    (cleanGroup = ["הזיעה","וליחה","סרוחה","וריעי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["תשעה", "משקין", "בזוב"] ∧
     (words.drop 21).take 4 = ["דמעת", "עינו", "ודם", "מגפתו"]) ∧
    (remaining 9 3 = 6 ∧ remaining 9 (3+2) = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFirstThreeOfNineLiquids
