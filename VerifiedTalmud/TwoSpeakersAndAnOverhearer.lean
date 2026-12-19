import VerifiedTalmud.Catalog
/-! 32a:16. Ravina switches the speakers. Let true designate a ḥaver for each principal, and let heard record that a different ḥaver overheard. Only the second pattern needs that listener. On 32b Rabbi allows reliance on the original ḥaver. Rabban Shimon ben Gamliel requires the second to tithe. Compare the remaining requirement for this listener. -/
namespace Talmud.TwoSpeakersAndAnOverhearer
open Catalog

def words : List String := ["אמר", "רבינא", "רישא", "בעם", "הארץ", "שאמר", "לחבר", "סיפא", "בחבר", "שאמר", "לעם", "הארץ", "וחבר", "אחר", "שומעו", "רבי"]

def context32ap16 : List String := ["אמר", "רבינא", "רישא", "בעם", "הארץ", "שאמר", "לחבר", "סיפא", "בחבר", "שאמר", "לעם", "הארץ", "וחבר", "אחר", "שומעו", "רבי"]
def context32bp1 : List String := ["סבר", "אותו", "חבר", "אוכל", "ואינו", "צריך", "לעשר", "דודאי", "עישורי", "מעשר", "ההוא", "חבר", "קמא", "עילויה", "ורבן", "שמעון", "בן", "גמליאל", "אומר", "לא", "יאכל", "עד", "שיעשר", "לפי", "שלא", "נחשדו", "חברים", "לתרום", "שלא", "מן", "המוקף", "ואמר", "ליה", "רבי", "מוטב", "שיחשדו", "חברים", "לתרום", "שלא", "מן", "המוקף", "ואל", "יאכילו", "עמי", "הארץ", "טבלים"]
def audience (owner receiver heard : Bool) :=
  (!owner && receiver) || (owner && !receiver && heard)
def needsTithe (relies alreadyTithed : Bool) := !relies && !alreadyTithed
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context32ap16.drop 0).take 2 = ["אמר", "רבינא"]) else
  if p = «rabi» then decide ((context32ap16.drop 15).take 1 = ["רבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context32bp1.drop 14).take 4 = ["ורבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (owner receiver : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 5 = ["רישא", "בעם", "הארץ", "שאמר", "לחבר"] ∧
     (words.drop 7).take 8 = ["סיפא", "בחבר", "שאמר", "לעם", "הארץ", "וחבר", "אחר", "שומעו"]) ∧
    (audience owner receiver true ≠ audience owner receiver false ↔ owner = true ∧ receiver = false) := by
  refine ⟨by decide, ?_⟩
  cases owner <;> cases receiver <;> decide

theorem consequence (done : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 4 = ["וחבר", "אחר", "שומעו", "רבי"]) ∧
    (((context32bp1.drop 1).take 6 = ["אותו", "חבר", "אוכל", "ואינו", "צריך", "לעשר"] ∧ (context32bp1.drop 19).take 4 = ["לא", "יאכל", "עד", "שיעשר"]) ∧ (needsTithe true done ≠ needsTithe false done ↔ done = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases done <;> decide

end Talmud.TwoSpeakersAndAnOverhearer
