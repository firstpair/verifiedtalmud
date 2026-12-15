import VerifiedTalmud.Catalog
/-! 132a:1–2. The first flag marks circumcision on the eighth day, the second Shabbat. “On the eighth day” means even on Shabbat. Rabbi Eliezer is the Tanna of the mishna, Rabbi Eliezer ben Hyrcanus. Thirteen covenants were made over circumcision, so it outweighs any mitzva with fewer, and the derivation can be refuted. -/
namespace Talmud.RabbiEliezerOnTheEighthDay
open Catalog

def paragraph1 : List String := ["שכן", "אם", "עבר", "זמנה", "בטלה", "אלא", "היינו", "טעמא", "דרבי", "אליעזר", "דאמר", "קרא", "(ויקרא", "יב,", "ג)", "וביום", "השמיני", "ימול", "בשר", "ערלתו", "ואפילו", "בשבת"]
def paragraph2 : List String := ["וליכתוב", "רחמנא", "במילה", "וליתו", "הנך", "וליגמור", "מיניה", "משום", "דאיכא", "למיפרך", "מה", "למילה", "שכן", "נכרתו", "עליה", "שלש", "עשרה", "בריתות:"]

def words : List String := paragraph1 ++ paragraph2
abbrev overrides (eighthDay isShabbat : Bool) : Bool := eighthDay || !isShabbat
abbrev weightier (covenants others : Nat) : Bool := decide (others < covenants)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 2 = ["דרבי", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 15).take 7 = ["וביום", "השמיני", "ימול", "בשר", "ערלתו", "ואפילו", "בשבת"]) ∧
    (overrides true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 34).take 6 = ["שכן", "נכרתו", "עליה", "שלש", "עשרה", "בריתות:"]) ∧
    (o < 13 → weightier 13 o = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [weightier]
  omega

end Talmud.RabbiEliezerOnTheEighthDay
