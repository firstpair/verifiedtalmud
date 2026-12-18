import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChewedStatus
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:10–11.
MODELING: Compare the initial explanation of Eliezer’s ruling and Nathan’s report of Eliezer. Hold the scope question fixed. Model the two proposed justifications for treating food already in the mouth as consumable without claiming every combination arises. -/

def reason (report : Option Person) (permittedStart chewed : Prop) :=
  (report = none ∧ permittedStart) ∨
  (report = some «rabbi-natan-habavli» ∧ chewed)

def attribution10 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "מַה", "פְלִיגִין", "בְּעֶבֶד", "וְאִשָּׁה.", "אֲבָל", "בִּשְׁאָר", "דְּבָרִים", "אַף", "רִבִּי", "אֱלִיעֶזֶר", "מוֹדֵי.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק", "מַתְנִיתָא", "אָמְרָה", "כֵן", "אוֹ", "נוֹדַע", "שֶׁהוּא", "טֵבֵל", "אוֹ", "מַעֲשֵׂר", "רִאשׁוֹן", "שֶׁלֹּא", "נִיטְּלָה", "תְרוּמָתוֹ", "אוֹ", "מַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁלֹּא", "נִפְדּוּ", "וְלֵית", "רִבִּי", "לִיעֶזֶר", "פַּלִּיג."]
def attribution11 : List String := ["מַה", "טַעֲמָא", "דְרִבִּי", "לִיעֶזֶר", "מִשּׁוּם", "שֶׁהִתְחִיל", "בְּהֵיתֵר.", "תַּנֵּי", "רִבִּי", "נָתַן", "אוֹמֵר.", "לֹא", "שֶׁהָיָה", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "מִשּׁוּם", "שֶׁהִתְחִיל", "בּוֹ", "בְהֵיתֵר.", "אֶלָּא", "שֶׁהָיָה", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "הַלָּעוּס", "כְּבָלוּעַ.", "אַף", "בְשַׁבָּת", "כֵּן.", "אַף", "בְפֶסַח", "כֵּן.", "אַף", "בְּיוֹם", "הַכִּיפּוּרִים", "כֵּן.", "אַף", "בְּנָזִיר", "כֵּן.", "אַף", "בִּנְבֵילוֹת", "כֵּן", "אַף", "בִּטְרֵיפוֹת", "כֵּן", "אַף", "בִּשְׁקָצִים", "כֵּן", "אַף", "בִּרְמָשִׂים", "כֵּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution10.drop 15).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution11.drop 21).take 5 = ["שֶׁהָיָה", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "הַלָּעוּס"]) else
  false

theorem divergence (s c : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (¬(reason none s c ↔ reason (some «rabbi-natan-habavli») s c) ↔
    (s ∧ ¬c) ∨ (¬s ∧ c)) := by
  refine ⟨by decide, ?_⟩
  unfold reason
  grind

theorem indistinguishable (s c : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((∀ r : Option Person, (r=none ∨ r=some «rabbi-natan-habavli») →
      reason r s c) ↔ s ∧ c) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have a := h none (Or.inl rfl)
    have b := h _ (Or.inr rfl)
    unfold reason at *
    grind
  · unfold reason
    grind

theorem startAlone :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (¬∃ f : Prop → Prop, ∀ s c, f s ↔ reason (some «rabbi-natan-habavli») s c) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have x := h True False
  have y := h True True
  simp [reason] at x y
  contradiction

end Talmud.ChewedStatus
