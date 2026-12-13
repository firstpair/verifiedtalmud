import VerifiedTalmud.Catalog
/-! 2:5:1. The congregation’s response consists of two repetitions of the court’s single word, once final punctuation and pointing are removed. Count the two parts of the formula once each, independently of the number of speakers. Omitting the ceremony changes the count by three only for the late case. -/
namespace Talmud.CourtAndCongregationAtTheNewMoon
open Catalog

def words : List String := ["משנה:", "רֹאשׁ", "בֵּית", "דִּין", "אוֹמֵר", "מְקוּדָּשׁ", "וְכָל", "הָעָם", "עוֹנִין", "אַחֲרָיו", "מְקוּדָּשׁ", "מְקוּדָּשׁ.", "בֵּין", "שֶׁנִּרְאָה", "בִזְמַנּוֹ", "בֵּין", "שֶׁלֹּא", "נִרְאָה", "בִזְמַנּוֹ", "מְקַדְּשִׁין", "אוֹתוֹ.", "רִבִּי", "אֶלְעָזָר", "בֵּי", "רַבִּי", "צָדוֹק", "אוֹמֵר", "אִם", "לֹא", "נִרְאָה", "בִזְמַנּוֹ", "אֵין", "מְקַדְּשִׁין", "אוֹתוֹ", "שֶׁכְּבָר", "קִידְּשׁוּהוּ", "שָׁמָיִם:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def response := ((words.drop 10).take 2).map letters
def call := ((words.drop 5).take 2).take 1 |>.map letters
def total (lateCounts timely : Bool) := if lateCounts || timely then call.length + response.length else 0

theorem textualCase  :
    ((words.drop 1).take 5 = ["רֹאשׁ", "בֵּית", "דִּין", "אוֹמֵר", "מְקוּדָּשׁ"] ∧
     (words.drop 6).take 6 = ["וְכָל", "הָעָם", "עוֹנִין", "אַחֲרָיו", "מְקוּדָּשׁ", "מְקוּדָּשׁ."]) ∧
    (call.length = 1 ∧ response = call ++ call) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 12).take 7 = ["בֵּין", "שֶׁנִּרְאָה", "בִזְמַנּוֹ", "בֵּין", "שֶׁלֹּא", "נִרְאָה", "בִזְמַנּוֹ"] ∧
     (words.drop 27).take 7 = ["אִם", "לֹא", "נִרְאָה", "בִזְמַנּוֹ", "אֵין", "מְקַדְּשִׁין", "אוֹתוֹ"]) ∧
    (total true t - total false t = 3 ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CourtAndCongregationAtTheNewMoon
