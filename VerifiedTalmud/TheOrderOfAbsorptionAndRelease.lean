import VerifiedTalmud.Catalog
/-! 108b:5, 108b:12, 108b:13, 108b:14. Assume the initial uptake of the text and release when boiling subsides. Count an item removed strictly earlier as absent at that event. Equality is assigned to presence for this comparison. Within the first interpretation of Rabbi Yehuda HaNasi’s words, uptake can occur without release. The item can remain affected while no transfer to the rest is established. In the second interpretation release follows uptake while the item is still present. Compare the transfer to the rest with the disputed status of the original item. The reply lets a prior prohibition endure even after release. It changes the result only for uptake followed by release, leaving the next page’s objection about absence of uptake distinct. -/
namespace Talmud.TheOrderOfAbsorptionAndRelease
open Catalog

def paragraph5 : List String := ["סוף", "סוף", "כי", "נייח", "הדר", "פליט", "כשקדם", "וסילקו"]
def paragraph12 : List String := ["מאי", "לא", "ניער", "ולא", "כסה", "אילימא", "לא", "ניער", "כלל", "ולא", "כסה", "כלל", "מבלע", "בלע", "מפלט", "לא", "פלט"]
def paragraph13 : List String := ["ואלא", "לא", "ניער", "בתחלה", "אלא", "בסוף", "ולא", "כסה", "בתחלה", "אלא", "בסוף", "אמאי", "הא", "בלע", "והא", "פלט"]
def paragraph14 : List String := ["קסבר", "אפשר", "לסוחטו", "אסור"]
def context108bp4 : List String := ["אלא", "לעולם", "קסבר", "רב", "חלב", "נמי", "אסור", "והכא", "במאי", "עסקינן", "כגון", "שנפל", "לתוך", "יורה", "רותחת", "דמבלע", "בלע", "מפלט", "לא", "פלט"]
def context108bp11 : List String := ["אמר", "רבי", "נראין", "דברי", "ר'", "יהודה", "בשלא", "ניער", "ושלא", "כסה", "ודברי", "חכמים", "בשניער", "וכסה"]
def context109ap1 : List String := ["מכלל", "דר'", "יהודה", "סבר", "כי", "ניער", "מתחלה", "ועד", "סוף", "וכסה", "מתחלה", "ועד", "סוף", "אסור", "אמאי", "הא", "לא", "בלע", "כלל"]
def words : List String := paragraph5 ++ paragraph12 ++ paragraph13 ++ paragraph14

def transferred (absorbed released presentAtRelease : Bool) := absorbed && released && presentAtRelease
def retained (absorbed released persistent : Bool) := absorbed && (!released || persistent)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context108bp4.drop 3).take 1 = ["רב"]) else
  if p = «rabi» then decide ((context108bp11.drop 0).take 2 = ["אמר", "רבי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context108bp11.drop 5).take 1 = ["יהודה"]) else
  false

theorem withdrawal (release removal : Nat) :
    (inPassage «rav» = true ∧
     (context108bp4.drop 15).take 5 = ["דמבלע", "בלע", "מפלט", "לא", "פלט"] ∧
     (words.drop 0).take 8 = ["סוף", "סוף", "כי", "נייח", "הדר", "פליט", "כשקדם", "וסילקו"]) ∧
    (transferred true true (decide (release ≤ removal)) = false ↔ removal < release) := by
  refine ⟨by decide, ?_⟩
  simp [transferred]

theorem neverMoved (present rule : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 11 = ["לא", "ניער", "כלל", "ולא", "כסה", "כלל", "מבלע", "בלע", "מפלט", "לא", "פלט"]) ∧
    (transferred true false present = false ∧ retained true false rule = true) := by
  refine ⟨by decide, ?_⟩
  cases present <;> cases rule <;> decide

theorem lateMovement (rule : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 26).take 5 = ["לא", "ניער", "בתחלה", "אלא", "בסוף"] ∧
     (words.drop 37).take 4 = ["הא", "בלע", "והא", "פלט"]) ∧
    (transferred true true true = true ∧ retained true true rule = rule) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

theorem persistence (a r : Bool) :
    (inPassage «rabi» = true ∧
     (context109ap1.drop 15).take 4 = ["הא", "לא", "בלע", "כלל"] ∧
     (words.drop 41).take 4 = ["קסבר", "אפשר", "לסוחטו", "אסור"]) ∧
    (retained a r true ≠ retained a r false ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.TheOrderOfAbsorptionAndRelease
