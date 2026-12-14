import VerifiedTalmud.Catalog
/-! 16a:2–4. The first flag selects Reish Lakish’s reason, that exile atones; without it the reason is Rabbi Ḥiyya bar Abba’s, public self-abasement. Moving from one synagogue to another is exile but is not public. A modest vessel has been exposed. The first flag marks the vessel kept concealed, the second its being brought to the square. -/
namespace Talmud.GoingOutToTheSquare
open Catalog

def paragraph2 : List String := ["רחוב", "תיבה", "ושקים", "אפר", "אפר", "קבורה", "ומוריה", "סימן:", "למה", "יוצאין", "לרחוב", "ר'", "חייא", "בר", "אבא", "אמר", "לומר", "זעקנו", "בצנעא", "ולא", "נענינו", "נבזה", "עצמנו", "בפרהסיא"]
def paragraph3 : List String := ["ריש", "לקיש", "אמר", "גלינו", "גלותינו", "מכפרת", "עלינו", "מאי", "בינייהו", "איכא", "בינייהו", "דגלי", "מבי", "כנישתא", "לבי", "כנישתא"]
def paragraph4 : List String := ["ולמה", "מוציאין", "את", "התיבה", "לרחובה", "של", "עיר", "אמר", "ר'", "יהושע", "בן", "לוי", "לומר", "כלי", "צנוע", "היה", "לנו", "ונתבזה", "בעוונינו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fulfilled (exileReason wentToSquare movedSynagogue : Bool) := wentToSquare || (exileReason && movedSynagogue)
abbrev arkExposed (modestVessel broughtToSquare : Bool) := modestVessel && broughtToSquare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 12).take 6 = ["חייא", "בר", "אבא", "אמר", "לומר", "זעקנו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 24).take 4 = ["ריש", "לקיש", "אמר", "גלינו"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 49).take 5 = ["יהושע", "בן", "לוי", "לומר", "כלי"]) else
  false

theorem textualCase (e m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 21).take 3 = ["נבזה", "עצמנו", "בפרהסיא"] ∧
     (words.drop 35).take 5 = ["דגלי", "מבי", "כנישתא", "לבי", "כנישתא"]) ∧
    (fulfilled false false true = false ∧ fulfilled true false true = true ∧ fulfilled e true m = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 53).take 6 = ["כלי", "צנוע", "היה", "לנו", "ונתבזה", "בעוונינו"]) ∧
    (arkExposed true true = true ∧ arkExposed m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GoingOutToTheSquare
