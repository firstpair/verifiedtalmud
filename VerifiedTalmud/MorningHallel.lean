import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Pesachim 117a:19. SOURCE: four consecutive responses to the question
of Hallel's occasion. MODEL: record the named opponent in each attribution.
The shared opening words are deliberately kept separate from the occasion. -/
namespace Talmud.MorningHallel
open Catalog

def episode (p q : Person) :=
  (p,q) ∈ [(«rabbi-elazar-hamodai»,«sisera»),(«rabbi-elazar-b-azaryah»,«sennacherib»),(«rabbi-akiva»,«nebuchadnezzar»),(«rabbi-yose-hagelili»,«haman»)]

def voices (q p : Person) :=
  (q = «sisera» ∧ (p = «deborah» ∨ p = «barak»)) ∨ (q = «sennacherib» ∧ p = «hezekiah») ∨
  (q = «nebuchadnezzar» ∧ p = «chananiah-mishael-and-azariah») ∨
  (q = «haman» ∧ (p = «mordekhai» ∨ p = «esther»))

def attribution19 : List String := ["רבי", "אלעזר", "המודעי", "אומר", "דבורה", "וברק", "אמרוהו", "בשעה", "שעמד", "עליהם", "סיסרא", "הם", "אמרו", "לא", "לנו", "ורוח", "הקודש", "משיבה", "ואומרת", "להם", "למעני", "למעני", "אעשה", "ר'", "אלעזר", "בן", "עזריה", "אומר", "חזקיה", "וסייעתו", "אמרוהו", "בשעה", "שעמד", "עליהם", "סנחריב", "הם", "אמרו", "לא", "לנו", "ומשיבה", "וכו'", "רבי", "עקיבא", "אומר", "חנניה", "מישאל", "ועזריה", "אמרוהו", "בשעה", "שעמד", "עליהם", "נבוכדנצר", "הרשע", "הם", "אמרו", "לא", "לנו", "ומשיבה", "וכו'", "רבי", "יוסי", "הגלילי", "אומר", "מרדכי", "ואסתר", "אמרוהו", "בשעה", "שעמד", "עליהם", "המן", "הרשע", "הם", "אמרו", "לא", "לנו", "ומשיבה", "וכו'"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-hamodai» then decide ((attribution19.drop 0).take 3 = ["רבי", "אלעזר", "המודעי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution19.drop 24).take 3 = ["אלעזר", "בן", "עזריה"]) else
  if p = «rabbi-akiva» then decide ((attribution19.drop 41).take 2 = ["רבי", "עקיבא"]) else
  if p = «sisera» then decide ((attribution19.drop 10).take 1 = ["סיסרא"]) else
  if p = «sennacherib» then decide ((attribution19.drop 34).take 1 = ["סנחריב"]) else
  if p = «nebuchadnezzar» then decide ((attribution19.drop 51).take 1 = ["נבוכדנצר"]) else
  if p = «deborah» then decide ((attribution19.drop 4).take 1 = ["דבורה"]) else
  if p = «barak» then decide ((attribution19.drop 5).take 1 = ["וברק"]) else
  if p = «hananiah-of-daniel» then decide ((attribution19.drop 44).take 1 = ["חנניה"]) else
  if p = «mishael-of-daniel» then decide ((attribution19.drop 45).take 1 = ["מישאל"]) else
  if p = «azariah-of-daniel» then decide ((attribution19.drop 46).take 1 = ["ועזריה"]) else
  if p = «rabbi-yose-hagelili» then decide ((attribution19.drop 59).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  if p = «mordekhai» then decide ((attribution19.drop 63).take 1 = ["מרדכי"]) else
  if p = «esther» then decide ((attribution19.drop 64).take 1 = ["ואסתר"]) else
  if p = «haman» then decide ((attribution19.drop 69).take 1 = ["המן"]) else
  false

theorem distinct (a b x : Person) (h : episode a x) (k : episode b x) : (participant «rabbi-elazar-hamodai» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «sisera» = true ∧
     participant «sennacherib» = true ∧
     participant «nebuchadnezzar» = true ∧
     participant «rabbi-yose-hagelili» = true ∧
     participant «haman» = true) ∧
    (a = b) := by
  refine ⟨by decide, ?_⟩
  simp [episode] at h k
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases k with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;> first | rfl | revert e; decide

theorem paired : episode «rabbi-elazar-hamodai» «sisera» ∧ voices «sisera» «deborah» ∧ voices «sisera» «barak» ∧ «deborah» ≠ «barak» := by
  unfold episode voices
  decide

theorem noUniqueVoice : (participant «sisera» = true ∧
     participant «deborah» = true ∧
     participant «barak» = true) ∧
    (¬∀ x a b, voices x a → voices x b → a = b) := by
  refine ⟨by decide, ?_⟩
  exact fun h => paired.2.2.2 (h _ _ _ paired.2.1 paired.2.2.1)

theorem otherReports : (participant «hananiah-of-daniel» = true ∧
     participant «mishael-of-daniel» = true ∧
     participant «azariah-of-daniel» = true ∧
     participant «rabbi-yose-hagelili» = true ∧
     participant «haman» = true ∧
     participant «mordekhai» = true ∧
     participant «esther» = true) ∧
    (episode «rabbi-elazar-b-azaryah» «sennacherib» ∧ voices «sennacherib» «hezekiah» ∧
    episode «rabbi-akiva» «nebuchadnezzar» ∧ voices «nebuchadnezzar» «chananiah-mishael-and-azariah» ∧
    episode «rabbi-yose-hagelili» «haman» ∧ voices «haman» «mordekhai» ∧ voices «haman» «esther») := by
  refine ⟨by decide, ?_⟩
  unfold episode voices
  decide

end Talmud.MorningHallel
