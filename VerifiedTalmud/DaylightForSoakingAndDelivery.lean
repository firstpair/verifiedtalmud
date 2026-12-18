import VerifiedTalmud.Catalog
/-! 17b:6–7. Take two independent tasks starting at the same time. Compare soaking to its stated stage and delivery to a nearby place. Assume both start before Shabbat and all other conditions hold. Beit Hillel allows both starts without these duration tests. -/
namespace Talmud.DaylightForSoakingAndDelivery
open Catalog

def paragraph6 : List String := ["מתני׳", "ב\"ש", "אומרים", "אין", "שורין", "דיו", "וסמנים", "וכרשינין", "אלא", "כדי", "שישורו", "מבעוד", "יום", "וב\"ה", "מתירין", "ב\"ש", "אומרים", "אין", "נותנין", "אונין", "של", "פשתן", "לתוך", "התנור", "אלא", "כדי", "שיהבילו", "מבעוד", "יום", "ולא", "את", "הצמר", "ליורה", "אלא", "כדי", "שיקלוט", "העין", "וב\"ה", "מתירין"]
def paragraph7 : List String := ["ב\"ש", "אומרים", "אין", "פורסין", "מצודות", "חיה", "ועופות", "ודגים", "אלא", "כדי", "שיצודו", "מבעוד", "יום", "וב\"ה", "מתירין", "ב\"ש", "אומרים", "אין", "מוכרין", "לנכרי", "ואין", "טוענין", "עמו", "ואין", "מגביהין", "עליו", "אלא", "כדי", "שיגיע", "למקום", "קרוב", "ובית", "הלל", "מתירין", "ב\"ש", "אומרים", "אין", "נותנין", "עורות", "לעבדן", "ולא", "כלים", "לכובס", "נכרי", "אלא", "כדי", "שיעשו", "מבעוד", "יום", "ובכולן", "בית", "הלל", "מתירין", "עם"]

def words : List String := paragraph6 ++ paragraph7
abbrev enough2086 (left soak travel : Nat) := soak ≤ left ∧ travel ≤ left

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 1).take 1 = ["ב\"ש"]) else
  if p = «hillel» then decide ((words.drop 13).take 1 = ["וב\"ה"]) else
  false

theorem textualCase (l s t : Nat) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 8).take 7 = ["אלא", "כדי", "שישורו", "מבעוד", "יום", "וב\"ה", "מתירין"] ∧
     (words.drop 65).take 8 = ["אלא", "כדי", "שיגיע", "למקום", "קרוב", "ובית", "הלל", "מתירין"]) ∧
    (enough2086 l s t ↔ max s t ≤ l) := by
  refine ⟨by decide, ?_⟩
  unfold enough2086
  omega

theorem consequence (l s t : Nat) :
    (inPassage «shammai» = true ∧
     inPassage «hillel» = true ∧
     (words.drop 8).take 7 = ["אלא", "כדי", "שישורו", "מבעוד", "יום", "וב\"ה", "מתירין"] ∧
     (words.drop 65).take 8 = ["אלא", "כדי", "שיגיע", "למקום", "קרוב", "ובית", "הלל", "מתירין"]) ∧
    ((¬ enough2086 l s t ∧ enough2086 (l+1) s t) ↔ max s t = l+1) := by
  refine ⟨by decide, ?_⟩
  unfold enough2086
  omega

end Talmud.DaylightForSoakingAndDelivery
