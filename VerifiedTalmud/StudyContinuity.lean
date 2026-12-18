import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
import VerifiedTalmud.StudySubstitution
/-! SOURCE Jerusalem Pesachim 3:7:5–6 and Jerusalem Chagigah 1:7:6. MODELING Apply the Caesarean proviso after each withdrawal. A person may withdraw only while another performer remains. This differs from simultaneous decisions based on one earlier snapshot. -/
namespace Talmud.StudyContinuity
open Catalog

def pesachWords : List String := ["בְּשֶׁיֶּשׁ", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה.", "אֲבָל", "אִם", "אֵין", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה", "הַמַּעֲשֶׂה", "קוֹדֵם."]
def festivalWords : List String := ["בְּשֶׁיֵּשׁ", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה.", "אֲבָל", "אִם", "אֵין", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה", "הַמַּעֲשֶׂה", "קוֹדֵם", "לַתַּלְמוּד."]

open StudySubstitution
def remaining (a : Person → Prop) (skip : List Person) (p : Person) := a p ∧ p ∉ skip
inductive Safe (a : Person → Prop) : List Person → Prop where
  | start : Safe a []
  | withdraw {s : List Person} {p : Person} :
      Safe a s → defer p (remaining a s) → Safe a (p :: s)
def attribution5 : List String := ["מַהוּ", "[שֶׁאֵין]", "שְׁבִיתַת", "הָרְשׁוּת.", "אֶצֶל", "רַבּוֹ", "אוֹ", "אֶצֶל", "מִי", "שֶׁהוּא", "גָדוֹל", "מִמֶּנּוּ", "בְחָכְמָה.", "כָּךְ", "שָׁנָה", "רִבִּי.", "הַמַּעֲשֶׂה", "קוֹדֵם", "לַתַּלְמוּד.", "נִמְנוּ", "בַּעֲלִיַּית", "בֵּית", "אָרִוֹס", "בְּלוֹד.", "הַתַּלְמוּד", "קוֹדֵם", "לַמַּעֲשֶׂה."]
def attribution6 : List String := ["רִבִּי", "אַבָּהוּ", "שָׁלַח", "לְרִבִּי", "חֲנִינָה", "בְרֵיהּ", "יִזְכֵּי", "בְטִיבֵּרִיָּה.", "אֲתוֹן", "וְאָמְרוּן", "לֵיהּ.", "גְּמַל", "הוּא", "חֶסֶד.", "שְׁלַח", "וַאֲמַר", "לֵיהּ.", "הֲמִבְּלִי", "אֵין", "קְבָרִים", "בְּקַיְסָרִין", "שְׁלַחְתִּיךָ", "לְטִבֵּרִיָּא.", "שֶׁכְּבָר", "נִמְנוּ", "וְגָמְרוּ", "בַּעֲלִיַית", "בֵּית", "אָרִוֹס", "בְּלוֹד", "שֶׁהַתַּלְמוּד", "קוֹדֵם", "לַמַּעֲשֶׂה.", "רַבָּנִין", "דְּקַיְסָרִין", "אָמְרִין.", "הָדָא", "דְתֵימַר.", "בְּשֶׁיֶּשׁ", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה.", "אֲבָל", "אִם", "אֵין", "שָׁם", "מִי", "שֶׁיַּעֲשֶׂה", "הַמַּעֲשֶׂה", "קוֹדֵם.", "דְּלֹמָא.", "רִבִּי", "חִיָיה", "רִבִּי", "יַסַי", "רִבִּי", "אִימִּי", "עֲנוֹן", "לְמֵיתֵי", "גַּבֵּי", "רִבִּי", "אֶלְעָזָר.", "אֲמַר", "לוֹן.", "אָן", "הֲוִיתוֹן.", "אָמְרִין", "לֵיהּ.", "גְּמַל", "חֶסֶד.", "אֲמַר", "לוֹן.", "וְלָא", "הֲוָה", "תַמָּן", "חוֹרָנִין.", "אָמְרִין", "לֵיהּ.", "מָגוֹר", "הֲוָה."]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution5.drop 14).take 2 = ["שָׁנָה", "רִבִּי."]) else
  if p = «rabbi-abahu» then decide ((attribution6.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rebbi-hananiah-b-rebbi-abbahu» then decide ((attribution6.drop 3).take 3 = ["לְרִבִּי", "חֲנִינָה", "בְרֵיהּ"]) else
  if p = «hiyya-neighbor-charity» then decide ((attribution6.drop 51).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «rabbi-assi» then decide ((attribution6.drop 53).take 2 = ["רִבִּי", "יַסַי"]) else
  if p = «rabbi-ammi» then decide ((attribution6.drop 55).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution6.drop 60).take 2 = ["רִבִּי", "אֶלְעָזָר."]) else
  false

theorem preserve (a : Person → Prop) (s : List Person) (safe : Safe a s)
    (initial : a «rebbi-hananiah-b-rebbi-abbahu») : (participant «rabbi-abahu» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «hiyya-neighbor-charity» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (∃ p, remaining a s p) := by
  refine ⟨by decide, ?_⟩
  cases safe with
  | start => exact ⟨«rebbi-hananiah-b-rebbi-abbahu»,initial,by simp⟩
  | withdraw _ h =>
    rename_i s p
    obtain ⟨q,⟨hq,hqs⟩,hne⟩ := h
    exact ⟨q,hq,by simp [hne,hqs]⟩
theorem sole (a : Person → Prop) (s : List Person) (h : Safe a s)
    (initial : a «rebbi-hananiah-b-rebbi-abbahu») (none : ¬defer «rebbi-hananiah-b-rebbi-abbahu» (remaining a s)) :
    (participant «rabi» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «hiyya-neighbor-charity» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (∀ p, remaining a s p ↔ p = «rebbi-hananiah-b-rebbi-abbahu») := by
  refine ⟨by decide, ?_⟩
  obtain ⟨q,hq⟩ := (preserve a s h initial).2
  have e : q = «rebbi-hananiah-b-rebbi-abbahu» := Classical.byContradiction fun n => none ⟨q,hq,n⟩
  subst q
  exact necessary _ _ (show sent «rabbi-abahu» «rebbi-hananiah-b-rebbi-abbahu» from ⟨rfl,rfl⟩) hq |>.mp none
theorem impossible (a : Person → Prop) (s : List Person) (initial : a «rebbi-hananiah-b-rebbi-abbahu»)
    (all : ∀ p, a p → p ∈ s) : (participant «rabbi-abahu» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «hiyya-neighbor-charity» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (¬Safe a s) := by
  refine ⟨by decide, ?_⟩
  intro h
  obtain ⟨p,hp,n⟩ := (preserve a s h initial).2
  exact n (all p hp)
theorem endings : (participant «rabbi-abahu» = true ∧
     participant «rebbi-hananiah-b-rebbi-abbahu» = true ∧
     participant «hiyya-neighbor-charity» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    (pesachWords.length + 1 = festivalWords.length ∧ pesachWords.length = 12) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StudyContinuity
