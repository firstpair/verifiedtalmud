import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 85a:4–5, 85a:6–7. After the exchange of Yoḥana and Mamre with Moses about taking straw to a grain town, separate preferred origin and preparation from validity once brought. Assume clean sound grain. Assume sieving removes all dust. Rabbi Natan’s later oil-assisted hand test concerns dust, whereas infestation still disqualifies. -/
namespace Talmud.GrainAndTheSievingTest
open Catalog

def paragraph4 : List String := ["מתני׳", "אין", "מביאין", "לא", "מבית", "הזבלים", "ולא", "מבית", "השלחים", "ולא", "מבית", "האילן", "ואם", "הביא", "כשר"]
def paragraph5 : List String := ["כיצד", "הוא", "עושה", "נרה", "שנה", "ראשונה", "ובשנה", "שניה", "זורעה", "קודם", "לפסח", "שבעים", "יום", "והוא", "עושה", "סולת", "מרובה"]
def paragraph6 : List String := ["כיצד", "בודק", "הגזבר", "מכניס", "ידו", "לתוכן", "עלה", "בה", "אבק", "פסולה", "עד", "שינפנה"]
def paragraph7 : List String := ["ואם", "התליעה", "פסולה:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context85ap3 : List String := ["וכולן", "אינן", "באות", "אלא", "מן", "המובחר", "כו':", "אמרי", "ליה", "יוחנא", "וממרא", "למשה", "תבן", "אתה", "מכניס", "לעפריים", "אמר", "להו", "אמרי", "אינשי", "למתא", "ירקא", "ירקא", "שקול:"]
def context85ap11 : List String := ["וקוצר", "ומעמר", "ודש", "וזורה", "ובורר", "וטוחן", "ומרקד", "ומביא", "אצל", "גזבר", "וגזבר", "מכניס", "ידו", "לתוכה", "אם", "עלתה", "בה", "אבק", "אומר", "לו", "חזור", "ונפה", "אותה", "שניה", "משום", "רבי", "נתן", "אמרו", "גזבר", "סך", "ידו", "שמן", "ומכניס", "לתוכה", "עד", "שמעלה", "כל", "אבקה"]
def quality (preferred clean infested : Bool) := (preferred, clean && !infested)
def sieve (_dust worms : Bool) := quality true true worms
def inPassage (p : Person) : Bool :=
  if p = «yohana-of-egypt» then decide ((context85ap3.drop 7).take 3 = ["אמרי", "ליה", "יוחנא"]) else
  if p = «mamre-of-egypt» then decide ((context85ap3.drop 10).take 1 = ["וממרא"]) else
  if p = «moses» then decide ((context85ap3.drop 11).take 5 = ["למשה", "תבן", "אתה", "מכניס", "לעפריים"]) else
  if p = «rabbi-natan-habavli» then decide ((context85ap11.drop 24).take 4 = ["משום", "רבי", "נתן", "אמרו"]) else
  false

theorem provenance (preferred : Bool) :
    (inPassage «yohana-of-egypt» = true ∧
     inPassage «mamre-of-egypt» = true ∧
     inPassage «moses» = true ∧
     (words.drop 12).take 3 = ["ואם", "הביא", "כשר"] ∧
     (words.drop 24).take 4 = ["קודם", "לפסח", "שבעים", "יום"]) ∧
    ((quality preferred true false).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases preferred <;> decide

theorem handTest (dust worms : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 38).take 6 = ["עלה", "בה", "אבק", "פסולה", "עד", "שינפנה"] ∧
     (words.drop 44).take 3 = ["ואם", "התליעה", "פסולה:"]) ∧
    ((sieve dust worms).2 = !worms) := by
  refine ⟨by decide, ?_⟩
  cases dust <;> cases worms <;> decide

end Talmud.GrainAndTheSievingTest
