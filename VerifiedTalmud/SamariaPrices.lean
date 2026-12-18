import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SamariaPrices
open Catalog
set_option autoImplicit false

def prices (p : Person) (f b s : Nat) := p=«rabbi-shmuel-b-nahmani» ∧ (f=s ∧ b=s+s)

def attribution19 : List String := ["דאמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "ר'", "יונתן", "מניין", "שכל", "מדותיו", "של", "הקב\"ה", "מדה", "כנגד", "מדה", "שנאמר", "(מלכים", "ב", "ז,", "א)", "ויאמר", "אלישע", "שמעו", "דבר", "ה'", "[וגו']", "כעת", "מחר", "סאה", "סלת", "בשקל", "וסאתים", "שעורים", "בשקל", "בשער", "שומרון", "וכתיב", "(מלכים", "ב", "ז,", "ב)", "ויען", "השליש", "אשר", "(המלך)", "נשען", "על", "ידו", "את", "איש", "האלהים", "ויאמר", "הנה", "ה'", "עושה", "ארובות", "בשמים", "היהיה", "הדבר", "הזה", "ויאמר", "הנך", "רואה", "בעיניך", "ומשם", "לא", "תאכל"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yonatan-reported-by-shmuel-bar-nahmani» then decide ((attribution19.drop 6).take 2 = ["ר'", "יונתן"]) else
  if p = «elisha» then decide ((attribution19.drop 22).take 1 = ["אלישע"]) else
  false

theorem ratio (f b s : Nat) (x : prices «rabbi-shmuel-b-nahmani» f b s) : (participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     participant «elisha» = true) ∧
    (b-f=s ∧ f+b=s+s+s) := by
  refine ⟨by decide, ?_⟩
  unfold prices at *
  grind

theorem split (f b s a c : Nat) (x : prices «rabbi-shmuel-b-nahmani» f b s) (k : a+c=s) : (participant «rabbi-yonatan-reported-by-shmuel-bar-nahmani» = true ∧
     participant «elisha» = true) ∧
    (a+(c+c)=f+c ∧ a+(c+c)=b-a) := by
  refine ⟨by decide, ?_⟩
  unfold prices at *
  grind

end Talmud.SamariaPrices
