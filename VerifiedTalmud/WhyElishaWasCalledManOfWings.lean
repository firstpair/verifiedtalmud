import VerifiedTalmud.Catalog
/-! 49a:7. Rabbi Yannai’s example prompts the account. Take its two observations as given. The name commemorates the agreement of the answer with what is seen on opening the hand. Model just the comparison of protective roles for dove and Israel. With the protection by wings affirmed, agreement requires the positive role ascribed to commandments. -/
namespace Talmud.WhyElishaWasCalledManOfWings
open Catalog

def words : List String := ["ואמאי", "קרי", "ליה", "בעל", "כנפים", "שפעם", "אחת", "גזרה", "מלכות", "רומי", "הרשעה", "גזירה", "על", "ישראל", "שכל", "המניח", "תפילין", "ינקרו", "את", "מוחו", "והיה", "אלישע", "מניחם", "ויוצא", "לשוק", "ראהו", "קסדור", "אחד", "רץ", "מפניו", "ורץ", "אחריו", "וכיון", "שהגיע", "אצלו", "נטלן", "מראשו", "ואחזן", "בידו", "אמר", "לו", "מה", "זה", "בידך", "אמר", "לו", "כנפי", "יונה", "פשט", "את", "ידו", "ונמצאו", "כנפי", "יונה", "לפיכך", "קורין", "אותו", "אלישע", "בעל", "כנפים"]
def context49ap6 : List String := ["גמ׳", "א\"ר", "ינאי", "תפילין", "צריכין", "גוף", "נקי", "כאלישע", "בעל", "כנפים", "מאי", "היא", "אביי", "אמר", "שלא", "יפיח", "בהן", "רבא", "אמר", "שלא", "יישן", "בהן"]
def context49ap8 : List String := ["ומאי", "שנא", "כנפי", "יונה", "משאר", "עופות", "משום", "דאמתיל", "כנסת", "ישראל", "ליונה", "שנאמר", "(תהלים", "סח,", "יד)", "כנפי", "יונה", "נחפה", "בכסף", "וגו'", "מה", "יונה", "כנפיה", "מגינות", "עליה", "אף", "ישראל", "מצות", "מגינות", "עליהן:"]


inductive Object where
  | phylacteries | wings
  deriving DecidableEq
def hand (opened : Bool) := if opened then Object.wings else Object.phylacteries
def protects (wing command : Bool) := wing == command

def inPassage (p : Person) : Bool :=
  if p = «elisha-the-master-of-the-wings» then decide ((words.drop 57).take 3 = ["אלישע", "בעל", "כנפים"]) else
  if p = «rabbi-yannai» then decide ((context49ap6.drop 1).take 2 = ["א\"ר", "ינאי"]) else
  false

theorem replyAndDisclosure (t : Bool) :
    (inPassage «elisha-the-master-of-the-wings» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 35).take 4 = ["נטלן", "מראשו", "ואחזן", "בידו"] ∧
     (words.drop 44).take 4 = ["אמר", "לו", "כנפי", "יונה"] ∧
     (words.drop 48).take 6 = ["פשט", "את", "ידו", "ונמצאו", "כנפי", "יונה"]) ∧
    ((hand t = .wings ↔ t = true) ∧ hand t ≠ hand (!t)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem imageOfProtection (c : Bool) :
    (inPassage «elisha-the-master-of-the-wings» = true ∧
     (context49ap8.drop 20).take 10 = ["מה", "יונה", "כנפיה", "מגינות", "עליה", "אף", "ישראל", "מצות", "מגינות", "עליהן:"] ∧
     (words.drop 54).take 6 = ["לפיכך", "קורין", "אותו", "אלישע", "בעל", "כנפים"]) ∧
    (protects true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhyElishaWasCalledManOfWings
