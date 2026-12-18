import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Sanhedrin 91a:14–16. Geviha’s reply before Alexander.
The claimants are identified by family heads. The appeal to equal descent is
distinct from the reply invoking lifetime settlement. This models the argument
in the narrative, not contemporary inheritance law. -/
namespace Talmud.AbrahamSettlement
open Catalog

def claims (p : Person) := p = «ishmael» ∨ p = «keturah»
def verse (father son : Person) := father = «abraham» ∧ (son = «ishmael» ∨ son = «isaac»)
def openClaim (p : Person) (settled : Prop) := claims p ∧ ¬settled
def cite0 : List String := ["ושוב", "פעם", "אחת", "באו", "בני", "ישמעאל", "ובני", "קטורה", "לדון", "עם", "ישראל", "לפני", "אלכסנדרוס", "מוקדון", "אמרו", "לו", "ארץ", "כנען", "שלנו", "ושלכם", "דכתיב", "(בראשית", "כה,", "יב)", "ואלה", "תולדות", "ישמעאל", "בן", "אברהם", "וכתיב", "(בראשית", "כה,", "יט)", "אלה", "תולדות", "יצחק", "בן", "אברהם"]
def cite1 : List String := ["אמר", "להן", "גביהא", "בן", "פסיסא", "לחכמים", "תנו", "לי", "רשות", "ואלך", "ואדון", "עמהם", "לפני", "אלכסנדרוס", "מוקדון", "אם", "ינצחוני", "אמרו", "הדיוט", "שבנו", "נצחתם", "ואם", "אני", "אנצח", "אותם", "אמרו", "להם", "תורת", "משה", "רבינו", "נצחתכם", "נתנו", "לו", "רשות", "הלך", "ודן", "עמהן"]
def cite2 : List String := ["אמר", "להם", "מהיכן", "אתם", "מביאין", "ראייה", "אמרו", "לו", "מן", "התורה", "אמר", "להן", "אף", "אני", "לא", "אביא", "ראייה", "אלא", "מן", "התורה", "שנאמר", "(בראשית", "כה,", "ה)", "ויתן", "אברהם", "את", "כל", "אשר", "לו", "ליצחק", "ולבני", "הפילגשים", "אשר", "לאברהם", "נתן", "אברהם", "מתנות", "אב", "שנתן", "אגטין", "לבניו", "בחייו", "ושיגר", "זה", "מעל", "זה", "כלום", "יש", "לזה", "על", "זה", "כלום", "מאי", "מתנות", "אמר", "ר'", "ירמיה", "בר", "אבא", "מלמד", "שמסר", "להם", "שם", "טומאה"]

def participant (p : Person) : Bool :=
  if p = «ishmael» then decide ((cite0.drop 3).take 3 = ["באו", "בני", "ישמעאל"]) else
  if p = «keturah» then decide ((cite0.drop 6).take 2 = ["ובני", "קטורה"]) else
  if p = «alexander» then decide ((cite0.drop 11).take 4 = ["לפני", "אלכסנדרוס", "מוקדון", "אמרו"]) else
  if p = «abraham» then decide ((cite0.drop 26).take 3 = ["ישמעאל", "בן", "אברהם"]) else
  if p = «isaac» then decide ((cite0.drop 35).take 3 = ["יצחק", "בן", "אברהם"]) else
  if p = «gevia-ben-pesisa» then decide ((cite1.drop 2).take 3 = ["גביהא", "בן", "פסיסא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((cite2.drop 56).take 4 = ["ר'", "ירמיה", "בר", "אבא"]) else
  false

private theorem quoted_core (p : Person) : claims p ∧ verse «abraham» p ↔ p = «ishmael» := by
  have : «keturah» ≠ «isaac» := by decide
  unfold claims verse
  grind

theorem quoted (p : Person) : (participant «keturah» = true ∧
     participant «alexander» = true ∧
     participant «isaac» = true) ∧
    (claims p ∧ verse «abraham» p ↔ p = «ishmael») := by
  refine ⟨by decide, ?_⟩
  have : «keturah» ≠ «isaac» := by decide
  unfold claims verse
  grind
private theorem missing_core (p : Person) : verse «abraham» p ∧ ¬claims p ↔ p = «isaac» := by
  have : «isaac» ≠ «ishmael» := by decide
  have : «isaac» ≠ «keturah» := by decide
  unfold verse claims
  grind

theorem missing (p : Person) : (participant «ishmael» = true ∧
     participant «keturah» = true ∧
     participant «alexander» = true) ∧
    (verse «abraham» p ∧ ¬claims p ↔ p = «isaac») := by
  refine ⟨by decide, ?_⟩
  have : «isaac» ≠ «ishmael» := by decide
  have : «isaac» ≠ «keturah» := by decide
  unfold verse claims
  grind
private theorem commonDefense_core (s : Prop) :
    (¬openClaim «ishmael» s ∧ ¬openClaim «keturah» s) ↔ s := by
  simp [openClaim,claims]

theorem commonDefense (s : Prop) :
    (participant «alexander» = true ∧
     participant «abraham» = true ∧
     participant «isaac» = true ∧
     participant «gevia-ben-pesisa» = true ∧
     participant «rav-yirmeyah-b-abba» = true) ∧
    ((¬openClaim «ishmael» s ∧ ¬openClaim «keturah» s) ↔ s) := by
  refine ⟨by decide, ?_⟩
  simp [openClaim,claims]
private theorem compatibility_core : verse «abraham» «ishmael» ∧ verse «abraham» «isaac» ∧ ¬openClaim «ishmael» True := by
  simp [verse,openClaim]

theorem compatibility : (participant «keturah» = true ∧
     participant «alexander» = true ∧
     participant «gevia-ben-pesisa» = true ∧
     participant «rav-yirmeyah-b-abba» = true) ∧
    (verse «abraham» «ishmael» ∧ verse «abraham» «isaac» ∧ ¬openClaim «ishmael» True) := by
  refine ⟨by decide, ?_⟩
  simp [verse,openClaim]

end Talmud.AbrahamSettlement
