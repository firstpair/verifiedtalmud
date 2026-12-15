import VerifiedTalmud.Catalog
/-! 12a:11–12. The first flag marks Beit Hillel’s view, the second Shabbat. Beit Shammai forbid comforting mourners and visiting the sick on Shabbat; Beit Hillel permit. רשב"א is Rabbi Shimon ben Elazar, as in the English, and the Rabban Shimon ben Gamliel he cites is taken to be the second. The visitor says two things: it is Shabbat, so one may not cry out, and healing is near. Rabbi Meir adds a third: Shabbat itself can bring compassion. ר"מ is Rabbi Meir. -/
namespace Talmud.SickVisitOnShabbatGreeting
open Catalog

def paragraph11 : List String := ["וכן", "היה", "רשב\"א", "אומר", "משום", "רשב\"ג", "אין", "משדכין", "את", "התינוקות", "לארס", "ולא", "את", "התינוק", "ללמדו", "ספר", "וללמדו", "אומנות", "ואין", "מנחמין", "אבלים", "ואין", "מבקרין", "חולין", "בשבת", "דברי", "בית", "שמאי", "וב\"ה", "מתירין:"]
def paragraph12 : List String := ["ת\"ר", "הנכנס", "לבקר", "את", "החולה", "אומר", "שבת", "היא", "מלזעוק", "ורפואה", "קרובה", "לבא", "ור\"מ", "אומר", "יכולה", "היא", "שתרחם"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayVisit (followsHillel onShabbat : Bool) : Bool := followsHillel || !onShabbat
abbrev addsCompassion (followsMeir : Bool) (lines : Nat) : Nat := if followsMeir then lines + 1 else lines

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 0).take 4 = ["וכן", "היה", "רשב\"א", "אומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 2 = ["משום", "רשב\"ג"]) else
  if p = «rabbi-meir» then decide ((words.drop 42).take 2 = ["ור\"מ", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 18).take 10 = ["ואין", "מנחמין", "אבלים", "ואין", "מבקרין", "חולין", "בשבת", "דברי", "בית", "שמאי"]) ∧
    (mayVisit h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 42).take 5 = ["ור\"מ", "אומר", "יכולה", "היא", "שתרחם"]) ∧
    (addsCompassion true n = n + 1 ∧ addsCompassion false 2 = 2) := by
  refine ⟨by decide, ?_⟩
  simp [addsCompassion]

end Talmud.SickVisitOnShabbatGreeting
