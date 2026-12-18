import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MingledKav
open Catalog
set_option autoImplicit false

def survives (p : Person) (s c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ s ∨ c

def attribution2 : List String := ["אמר", "רב", "אושעיא", "שפיר", "עבוד", "דאחיכו", "עליה", "מאי", "שנא", "חטין", "בשעורים", "דלא", "קאמר", "להו", "דהוה", "ליה", "מין", "בשאינו", "מינו", "ומין", "בשאינו", "מינו", "בטיל", "חטין", "בחיטין", "נמי", "נהי", "דלרבי", "יהודה", "לא", "בטיל", "לרבנן", "מבטל", "בטיל"]
def attribution9 : List String := ["וכן", "האשה", "ששאלה", "מחברתה:", "כי", "סליק", "רבי", "אבא", "אמר", "יהא", "רעוא", "דאימא", "מלתא", "דתתקבל", "כי", "סליק", "אשכחיה", "לר'", "יוחנן", "ורבי", "חנינא", "בר", "פפי", "ור'", "זירא", "ואמרי", "לה", "ר'", "אבהו", "ור'", "שמעון", "בן", "פזי", "ור'", "יצחק", "נפחא", "ויתבי", "וקאמרי", "אמאי", "ולבטיל", "מים", "ומלח", "לגבי", "עיסה", "אמר", "להו", "ר'", "אבא"]

def participant (p : Person) : Bool :=
  if p = «rav-hoshaya» then decide ((attribution2.drop 1).take 2 = ["רב", "אושעיא"]) else
  if p = «rabbi-abba» then decide ((attribution9.drop 6).take 2 = ["רבי", "אבא"]) else
  false

theorem wheat (c : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-hoshaya» = true) ∧
    (survives «rabbi-yehudah-b-ilai» True c ∧ (¬survives «rabbi-yehudah-b-ilai» False c ↔ ¬c)) := by
  refine ⟨by decide, ?_⟩
  unfold survives at *
  grind

theorem independent (c : Prop) : (participant «rabbi-abba» = true ∧
     participant «rav-hoshaya» = true) ∧
    ((∀ t, survives «rabbi-yehudah-b-ilai» t c) ↔ c) := by
  refine ⟨by decide, ?_⟩
  unfold survives at *
  constructor
  · intro h
    specialize h False
    grind
  · grind

end Talmud.MingledKav
