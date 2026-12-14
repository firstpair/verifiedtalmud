import VerifiedTalmud.Catalog
/-! 14a:14–15. The first flag marks the son’s view that the area between the Hall and the altar is not north; the second a conveying from the Hall entrance inward. Rabbi Elazar son of Rabbi Shimon is referred to only as “his son” and is not named. The first flag marks Rabbi Yehuda’s view that the courtyard sanctifies, the second a conveying outside the Sanctuary entrance. -/
namespace Talmud.RabbiShimonAndTheEntranceHall
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "אם", "תימצי", "לומר", "ר'", "שמעון", "סבר", "לה", "כבריה", "דאמר", "בין", "האולם", "ולמזבח", "צפון", "אין", "מחשבה", "מועלת", "בהולכת", "חטאות", "הפנימיות", "אלא", "מפתח", "אולם", "ולפנים"]
def paragraph15 : List String := ["ואם", "תמצי", "לומר", "סבר", "לה", "כרבי", "יהודה", "דאמר", "תוך", "עזרה", "מקדש", "אין", "מחשבה", "מועלת", "בהולכת", "סילוק", "בזיכין", "אלא", "מפתח", "היכל", "ולחוץ"]

def words : List String := paragraph14 ++ paragraph15
abbrev effectiveInner (sonView fromHallInward : Bool) := !sonView || fromHallInward
abbrev effectiveBowls (yehudaView outsideSanctuary : Bool) := !yehudaView || outsideSanctuary

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["ר'", "שמעון"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 10 = ["אין", "מחשבה", "מועלת", "בהולכת", "חטאות", "הפנימיות", "אלא", "מפתח", "אולם", "ולפנים"]) ∧
    (effectiveInner true false = false ∧ effectiveInner true true = true ∧ effectiveInner false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 10 = ["אין", "מחשבה", "מועלת", "בהולכת", "סילוק", "בזיכין", "אלא", "מפתח", "היכל", "ולחוץ"]) ∧
    (effectiveBowls true false = false ∧ effectiveBowls false o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RabbiShimonAndTheEntranceHall
