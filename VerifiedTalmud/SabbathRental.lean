import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SabbathRental
open Catalog
set_option autoImplicit false

/- Discrete opportunity window. The Sabbath boundary is start. -/
def canRent (p : Person) (arrival close start : Nat) :=
  ∃ t, arrival ≤ t ∧ t < close ∧ (p = «rabbi-hanina-b-yosef» ∨ t < start)

def attribution19 : List String := ["רבי", "חנינא", "בר", "יוסף", "ור'", "חייא", "בר", "אבא", "ור'", "אסי", "איקלעו", "לההוא", "פונדק", "דאתא", "נכרי", "מרי", "דפונדק", "בשבתא", "אמרו", "מהו", "למיגר", "מיניה", "שוכר", "כמערב", "דמי", "מה", "מערב", "מבעוד", "יום", "אף", "שוכר", "מבעוד", "יום"]
def attribution21 : List String := ["רבי", "חנינא", "בר", "יוסף", "אמר", "נשכור", "ור'", "אסי", "אמר", "לא", "נשכור", "אמר", "להו", "ר'", "חייא", "בר", "אבא", "נסמוך", "על", "דברי", "זקן", "ונשכור", "אתו", "שיילו", "ליה", "לרבי", "יוחנן", "אמר", "להן"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((attribution19.drop 4).take 4 = ["ור'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-assi» then decide ((attribution19.drop 8).take 2 = ["ור'", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution21.drop 25).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem disagreement (a c s : Nat) :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (canRent «rabbi-hanina-b-yosef» a c s ∧ ¬(∃ t, a≤t ∧ t<c ∧ t<s) ↔
    s≤a ∧ a<c) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨⟨t,u,v,_⟩,h⟩
    have x : ¬a<s := fun l => h ⟨a,by omega⟩
    omega
  · rintro ⟨u,v⟩
    refine ⟨⟨a,Nat.le_refl _,v,.inl rfl⟩,?_⟩
    rintro ⟨t,x,y,z⟩
    omega

theorem cutoff (s : Nat) :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (canRent «rabbi-hanina-b-yosef» s (s+1) s ∧ ¬ canRent «rabbi-hanina-b-yosef» s s s) := by
  refine ⟨by decide, ?_⟩
  constructor
  · exact ⟨s,Nat.le_refl _,by omega,.inl rfl⟩
  · rintro ⟨t,u,v,_⟩
    omega

end Talmud.SabbathRental
