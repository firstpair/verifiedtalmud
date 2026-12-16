import VerifiedTalmud.Catalog
/-! 3:5:5. Keep the opening mishna’s choice for arrivals from both sides and local status for neither. Vary only the disputed eastern case. For arrivals from the east the officers reading directs east, the Romans reading west. The other branches are held fixed. -/
namespace Talmud.TheTwoReadingsOfArrivalFromTheEast
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא.", "בָּאוּ", "גוֹיִם", "מִיכָּן", "וּמִיכָּן.", "לֹא", "בָאוּ", "גוֹיִם", "לֹא", "מִיכָּן", "וְלֹא", "מִיכָּן.", "בָּאוּ", "גוֹיִם", "מִן", "הַמִּזְרָח", "עֵירוּבִי", "לַמַּעֲרָב.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בַּמִּזְרָח.", "מָאן", "דָּמַר.", "בַּמִּזְרָח.", "בְּאִילֵּין", "טַקְסִיווֹטֵי.", "מָאן", "דָּמַר.", "בַּמַּעֲרָב.", "בְּאֵילֵּין", "רוֹמָאֵי."]

inductive Direction1045 where
  | east | west | choice | homeTown
  deriving DecidableEq
open Direction1045
def route1045 (e w officers : Bool) := if e then (if w then choice else if officers then east else west) else if w then east else homeTown

theorem textualCase (o : Bool) :
    ((words.drop 2).take 4 = ["בָּאוּ", "גוֹיִם", "מִיכָּן", "וּמִיכָּן."] ∧
     (words.drop 6).take 7 = ["לֹא", "בָאוּ", "גוֹיִם", "לֹא", "מִיכָּן", "וְלֹא", "מִיכָּן."]) ∧
    (route1045 true true o = choice ∧ route1045 false false o = homeTown) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (e w : Bool) :
    ((words.drop 13).take 6 = ["בָּאוּ", "גוֹיִם", "מִן", "הַמִּזְרָח", "עֵירוּבִי", "לַמַּעֲרָב."] ∧
     (words.drop 25).take 3 = ["בַּמִּזְרָח.", "בְּאִילֵּין", "טַקְסִיווֹטֵי."] ∧
     (words.drop 30).take 3 = ["בַּמַּעֲרָב.", "בְּאֵילֵּין", "רוֹמָאֵי."]) ∧
    (route1045 e w true ≠ route1045 e w false ↔ e = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

end Talmud.TheTwoReadingsOfArrivalFromTheEast
