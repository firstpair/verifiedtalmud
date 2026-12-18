import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DiscernEcho
open Catalog
set_option autoImplicit false

def rescue (p : Person) (a b c : Nat) := p=«judah» ∧ (a=1 ∧ b=2 ∧ c=3)

def attribution7 : List String := ["(בראשית", "לח,", "כה)", "הכר", "נא", "א\"ר", "חמא", "ברבי", "חנינא", "בהכר", "בישר", "לאביו", "בהכר", "בישרוהו", "בהכר", "בישר", "(בראשית", "לז,", "לב)", "הכר", "נא", "הכתנת", "בנך", "היא", "בהכר", "בישרוהו", "הכר", "נא", "למי"]
def attribution9 : List String := ["(בראשית", "לח,", "כו)", "ויכר", "יהודה", "ויאמר", "צדקה", "ממני", "היינו", "דאמר", "רב", "חנין", "בר", "ביזנא", "א\"ר", "שמעון", "חסידא", "יוסף", "שקדש", "ש\"ש", "בסתר", "זכה", "והוסיפו", "לו", "אות", "אחת", "משמו", "של", "הקב\"ה", "דכתיב", "(תהלים", "פא,", "ו)", "עדות", "ביהוסף", "שמו"]
def attribution10 : List String := ["יהודה", "שקדש", "ש\"ש", "בפרהסיא", "זכה", "ונקרא", "כולו", "על", "שמו", "של", "הקב\"ה", "כיון", "שהודה", "ואמר", "צדקה", "ממני", "יצתה", "בת", "קול", "ואמרה", "אתה", "הצלת", "תמר", "ושני", "בניה", "מן", "האור", "חייך", "שאני", "מציל", "בזכותך", "ג'", "מבניך", "מן", "האור", "מאן", "נינהו", "חנניה", "מישאל", "ועזריה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((attribution7.drop 6).take 3 = ["חמא", "ברבי", "חנינא"]) else
  if p = «jacob» then decide ((attribution7.drop 11).take 1 = ["לאביו"]) else
  if p = «rav-hanin-bar-bizna-sotah» then decide ((attribution9.drop 10).take 4 = ["רב", "חנין", "בר", "ביזנא"]) else
  if p = «rabbi-shimon-hasida» then decide ((attribution9.drop 15).take 2 = ["שמעון", "חסידא"]) else
  if p = «joseph» then decide ((attribution9.drop 17).take 1 = ["יוסף"]) else
  if p = «tamar» then decide ((attribution10.drop 22).take 1 = ["תמר"]) else
  if p = «hananiah-of-daniel» then decide ((attribution10.drop 37).take 1 = ["חנניה"]) else
  if p = «mishael-of-daniel» then decide ((attribution10.drop 38).take 1 = ["מישאל"]) else
  if p = «azariah-of-daniel» then decide ((attribution10.drop 39).take 1 = ["ועזריה"]) else
  false

def companions (group : Person) : List Person :=
  if group = «chananiah-mishael-and-azariah» then
    [«hananiah-of-daniel», «mishael-of-daniel», «azariah-of-daniel»]
  else []

theorem matching (a b c : Nat) (h : rescue «judah» a b c) : (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «jacob» = true ∧
     participant «rav-hanin-bar-bizna-sotah» = true ∧
     participant «rabbi-shimon-hasida» = true ∧
     participant «joseph» = true ∧
     participant «tamar» = true ∧
     participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «azariah-of-daniel» = true ∧
     (companions «chananiah-mishael-and-azariah»).Nodup ∧
     (companions «chananiah-mishael-and-azariah»).length = 3 ∧
     (companions «chananiah-mishael-and-azariah»).all participant = true) ∧
    (a+b=c ∧ a<c ∧ b<c) := by
  refine ⟨by decide, ?_⟩
  unfold rescue at *
  grind

theorem omission (a b c u v : Nat) (h : rescue «judah» a b c) (x : u≤a) (y : v≤b) : (participant «rabbi-hama-b-r-hanina» = true ∧
     participant «jacob» = true ∧
     participant «rav-hanin-bar-bizna-sotah» = true ∧
     participant «rabbi-shimon-hasida» = true ∧
     participant «joseph» = true ∧
     participant «tamar» = true ∧
     participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «azariah-of-daniel» = true ∧
     (companions «chananiah-mishael-and-azariah»).Nodup ∧
     (companions «chananiah-mishael-and-azariah»).length = 3 ∧
     (companions «chananiah-mishael-and-azariah»).all participant = true) ∧
    ((u+v=c ↔ u=a ∧ v=b)) := by
  refine ⟨by decide, ?_⟩
  unfold rescue at *
  grind

end Talmud.DiscernEcho
