import VerifiedTalmud.Catalog
/-! 101a:10. As thorns protect a breach, so the best among us protect us; the flags mark thorns and a breach to be guarded. Rabbi Yehoshua ben Ḥananya, who answered him; anyone the model marks as answering is he. -/
namespace Talmud.RabbiYehoshuaAndTheThorns
open Catalog

def words : List String := ["א\"ל", "ההוא", "צדוקי", "לרבי", "יהושע", "בן", "חנניה", "חדקאה", "דכתיב", "בכו", "(מיכה", "ז,", "ד)", "טובם", "כחדק", "אמר", "ליה", "שטיא", "שפיל", "לסיפיה", "דקרא", "דכתיב", "ישר", "ממסוכה", "ואלא", "מאי", "טובם", "כחדק", "כשם", "שחדקים", "הללו", "מגינין", "על", "הפירצה", "כך", "טובים", "שבנו", "מגינים", "עלינו", "דבר", "אחר", "טובם", "כחדק", "שמהדקין", "את", "הרשעים", "לגיהנם", "שנאמר", "(מיכה", "ד,", "יג)", "קומי", "ודושי", "בת", "ציון", "כי", "קרנך", "אשים", "ברזל", "ופרסותיך", "אשים", "נחושה", "והדיקות", "עמים", "רבים", "וגו':"]

abbrev protects (thorns breach : Bool) : Bool := thorns && breach
abbrev answered (p : Person) : Bool := decide (p = «rabbi-yehoshua-b-hananyah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "חנניה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 28).take 6 = ["כשם", "שחדקים", "הללו", "מגינין", "על", "הפירצה"]) ∧
    (protects true true = true ∧ protects false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 4).take 3 = ["יהושע", "בן", "חנניה"]) ∧
    (∀ p : Person, answered p = true → p = «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RabbiYehoshuaAndTheThorns
