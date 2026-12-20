import VerifiedTalmud.Catalog
/-! 10a:3. Restrict to the baraita’s alternative reading in which an unchanged vessel supplies no new ritual disqualification. For sufficiently long exposure, finding it still open activates the contrasting danger concern. This describes the textual comparison alone. Rav Yitzḥak son of Rav Yehuda places the starting point nearby. In the text’s discrete duration model the corrected threshold includes returning. Characterize all intervals reaching the first threshold alone. -/
namespace Talmud.TwoStandardsForAnUnchangedVessel
open Catalog

def words : List String := ["ואילו", "ספק", "מים", "מגולים", "אסורין", "ש\"מ", "חמירא", "סכנתא", "מאיסורא", "ש\"מ"]
def context10ap4 : List String := ["תנן", "התם", "ג'", "משקין", "אסורין", "משום", "גלוי", "מים", "ויין", "וחלב", "כמה", "ישהו", "ויהיו", "אסורין", "כדי", "שיצא", "הרחש", "ממקום", "קרוב", "וישתה", "וכמה", "מקום", "קרוב", "א\"ר", "יצחק", "בריה", "דרב", "יהודה", "כדי", "שיצא", "מתחת", "אוזן", "כלי", "וישתה"]
def context10ap2 : List String := ["(אי", "נמי", "טעמא", "דהניחה", "מגולה", "ובא", "ומצאה", "מכוסה", "מכוסה", "ובא", "ומצאה", "מגולה", "הא", "מצאה", "כמה", "שהניחה", "לא", "טומאה", "איכא", "ולא", "פסולה", "איכא)"]
def context10ap5 : List String := ["ישתה", "הא", "קא", "חזי", "ליה", "אלא", "ישתה", "ויחזור", "לחורו:"]


def exposed (startedOpen foundOpen : Bool) := startedOpen && foundOpen
def fullInterval (outward drinking back : Nat) := outward + drinking + back

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((context10ap4.drop 24).take 4 = ["יצחק", "בריה", "דרב", "יהודה"]) else
  false

theorem comparison (a b : Bool) :
    ((context10ap2.drop 12).take 4 = ["הא", "מצאה", "כמה", "שהניחה"] ∧
     (words.drop 0).take 5 = ["ואילו", "ספק", "מים", "מגולים", "אסורין"] ∧
     (words.drop 6).take 3 = ["חמירא", "סכנתא", "מאיסורא"]) ∧
    ((a = b ∧ exposed a b = true) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem returnTrip (outward drink back t : Nat) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (context10ap5.drop 5).take 4 = ["אלא", "ישתה", "ויחזור", "לחורו:"] ∧
     (words.drop 1).take 3 = ["ספק", "מים", "מגולים"]) ∧
    ((outward + drink ≤ t ∧ t < fullInterval outward drink back) ↔ (outward + drink ≤ t ∧ t - (outward + drink) < back)) := by
  refine ⟨by decide, ?_⟩
  unfold fullInterval
  omega

end Talmud.TwoStandardsForAnUnchangedVessel
