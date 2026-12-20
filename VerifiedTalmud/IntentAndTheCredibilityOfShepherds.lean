import VerifiedTalmud.Catalog
/-! 35a:8–9, 35a:10, 35a:22. Within the two examples in the gloss the deciding factor is intentional causation. An indirect means with that intention is excluded, while incidental conversation without it is outside that exclusion. Test the reading that requires a defensive response while pursuit is in progress. It gives no permission based on a retaliatory kick after the danger has passed. Leave the readings of Rabbi Yoḥanan and Rabbi Elazar unattributed. For mixed employment, reading the designation as the employer reverses which shepherd is trusted. The continuation explains why the priest may not expect the gift. Rabban Shimon ben Gamliel separately distinguishes one’s own animal. -/
namespace Talmud.IntentAndTheCredibilityOfShepherds
open Catalog

def paragraph8 : List String := ["זה", "הכלל", "כל", "שהוא", "לדעת", "אסור:", "לאיתויי", "מאי", "לאיתויי", "גרמא:"]
def paragraph9 : List String := ["שלא", "לדעת:", "לאיתויי", "מסיח", "לפי", "תומו:"]
def paragraph10 : List String := ["מתני׳", "היה", "בכור", "רדפו", "בעטו", "ועשה", "בו", "מום", "ה\"ז", "שוחטין", "עליו:"]
def paragraph22 : List String := ["וחד", "אמר", "רועי", "ישראל", "והן", "כהנים", "נאמנין"]
def context35ap11 : List String := ["גמ׳", "א\"ר", "פפא", "לא", "שנו", "אלא", "שבעטו", "בשעת", "רדיפה", "אבל", "לאחר", "רדיפה", "לא", "פשיטא"]
def context35ap18 : List String := ["גמ׳", "ר'", "יוחנן", "ור'", "אלעזר", "חד", "אמר", "רועי", "ישראל", "בי", "כהנים", "נאמנין", "ללגימא", "לא", "חיישינן"]
def context35ap21 : List String := ["ואתא", "רבן", "שמעון", "בן", "גמליאל", "למימר", "נאמן", "הוא", "על", "של", "חבירו", "ואינו", "נאמן", "על", "של", "עצמו", "ואתא", "רבי", "מאיר", "למימר", "החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו"]
def context35ap17 : List String := ["מתני׳", "כל", "המומין", "הראויין", "לבא", "בידי", "אדם", "רועי", "ישראל", "נאמנין", "רועים", "כהנים", "אינן", "נאמנין", "רשב\"ג", "אומר", "נאמן", "הוא", "על", "של", "חבירו", "ואין", "נאמן", "על", "של", "עצמו", "ר\"מ", "אומר", "החשוד", "על", "הדבר", "לא", "דנו", "ולא", "מעידו:"]
def context35bp1 : List String := ["מימר", "אמר", "לא", "שביק", "צורבא", "מרבנן", "ויהיב", "לדידי", "רועי", "כהנים", "והן", "ישראל", "אינן", "נאמנין", "דחיישינן", "ללגימא"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph22

def excluded (intent _direct : Bool) := intent
def defense (during revenge : Bool) := during && !revenge
def believed (namesEmployer shepherdPriest : Bool) := namesEmployer == shepherdPriest

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context35ap11.drop 2).take 1 = ["פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context35ap18.drop 2).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context35ap18.drop 4).take 1 = ["אלעזר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context35ap21.drop 1).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem indirection (direct intention : Bool) :
    ((words.drop 8).take 2 = ["לאיתויי", "גרמא:"] ∧
     (words.drop 12).take 4 = ["לאיתויי", "מסיח", "לפי", "תומו:"]) ∧
    (excluded true false ≠ excluded false direct ∧ excluded intention true = excluded intention false) := by
  refine ⟨by decide, ?_⟩
  cases direct <;> cases intention <;> decide

theorem pursuit (during revenge : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 10 = ["היה", "בכור", "רדפו", "בעטו", "ועשה", "בו", "מום", "ה\"ז", "שוחטין", "עליו:"]) ∧
    (defense during false = during ∧ defense false revenge = false) := by
  refine ⟨by decide, ?_⟩
  cases during <;> cases revenge <;> decide

theorem employer (priest : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context35ap17.drop 7).take 7 = ["רועי", "ישראל", "נאמנין", "רועים", "כהנים", "אינן", "נאמנין"] ∧
     (context35bp1.drop 2).take 6 = ["לא", "שביק", "צורבא", "מרבנן", "ויהיב", "לדידי"] ∧
     (words.drop 27).take 7 = ["וחד", "אמר", "רועי", "ישראל", "והן", "כהנים", "נאמנין"]) ∧
    (believed true priest ≠ believed false priest ∧ believed true priest = priest) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> decide

end Talmud.IntentAndTheCredibilityOfShepherds
