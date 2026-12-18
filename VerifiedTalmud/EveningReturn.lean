import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:1:13. Ordered times and the particular ground-placement objection transmitted by Simon. Does not classify other grounds for prohibition. -/
namespace Talmud.EveningReturn
open Catalog

def objection (p : Person) (removed sundown returned : Nat) (ground : Prop) :=
  p = «rebbi-simon-b-thaddeus» ∧ removed < sundown ∧ sundown ≤ returned ∧ ground

def attribution13 : List String := ["נְטָלוֹ", "מִבְּעוֹד", "יוֹם", "מַחֲזִירוֹ", "מִבְּעוֹד", "יוֹם.", "נְטָלוֹ", "מִשֶּׁחֲשֵׁיכָה", "מַחֲזִירוֹ", "מִשֶּׁחֲשֵׁיכָה.", "נְטָלוֹ", "מִבְּעוֹד", "יוֹם", "וְקָדַשׁ", "עָלָיו", "הְיּוֹם.", "רִבִּי", "סִימוֹן", "דתרי", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "הִנִּיחוֹ", "בָאָרֶץ", "אָסוּר", "לְטַלְטְלוֹ.", "רִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "מְשָׁרֵת", "הָיִיתִי", "אֶת", "רִבִּי", "חִיָיה", "הַגָּדוֹל", "וְהָיִיתִי", "מַעֲלֶה", "לוּ", "חַמִּין", "מִדִּיּוֹטֵי", "הַתַּחְתּוֹנָה", "לַדִּיּוֹטֵי", "הָעֶלְיוֹנָה", "וּמַחֲזִירָן", "לַכִּירָה.", "אָמַר", "רִבִּי", "יִרְמְיָה", "בֵּירִבִּי", "שִׁמְעוֹן.", "אֲפִילוּ", "מִכִּירָה", "שֶׁהֲבָלָהּ", "מְמוּעָט", "לַכִּירָה", "שֶׁהֲבָלָהּ", "מְרוּבֶּה.", "אָמַר", "רִבִּי", "אִמִּי.", "זִימְנִין", "סַגִּין", "יְתִיבִית", "קוֹמֵי", "רִבִּי", "הוֹשַׁעְיָה", "וְלָא", "שָׁמְעִית", "מִינֵּיהּ", "הָדָא", "מִילְּתָא.", "אָמַר", "רִבִּי", "זְרִיקָן", "לְרִבִּי", "זְעִירָא.", "לֹא", "שָׁמַע", "מִינֵּהּ", "מוּתָּר.", "שְׁמַע", "מִינָּהּ", "אָסוּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((attribution13.drop 18).take 4 = ["דתרי", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution13.drop 26).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-chiyya» then decide ((attribution13.drop 34).take 3 = ["רִבִּי", "חִיָיה", "הַגָּדוֹל"]) else
  if p = «rebbi-jeremiah-b-rebbi-simeon» then decide ((attribution13.drop 48).take 4 = ["רִבִּי", "יִרְמְיָה", "בֵּירִבִּי", "שִׁמְעוֹן."]) else
  if p = «rabbi-ammi» then decide ((attribution13.drop 60).take 2 = ["רִבִּי", "אִמִּי."]) else
  if p = «rabbi-zerika» then decide ((attribution13.drop 74).take 2 = ["רִבִּי", "זְרִיקָן"]) else
  if p = «rav-zera» then decide ((attribution13.drop 76).take 2 = ["לְרִבִּי", "זְעִירָא."]) else
  false

theorem sameSide (r s b : Nat) (g : Prop) (h : b < s ∨ s ≤ r) :
    (participant «rabbi-oshaya» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rebbi-jeremiah-b-rebbi-simeon» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-zerika» = true ∧
     participant «rav-zera» = true) ∧
    (¬ objection «rebbi-simon-b-thaddeus» r s b g) := by
  refine ⟨by decide, ?_⟩
  simp [objection]
  omega

theorem isolate (r s b : Nat) (h : r < s) (k : s ≤ b) (g : Prop) :
    (participant «rabbi-oshaya» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rebbi-jeremiah-b-rebbi-simeon» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-zerika» = true ∧
     participant «rav-zera» = true) ∧
    (objection «rebbi-simon-b-thaddeus» r s b g ↔ g) := by
  refine ⟨by decide, ?_⟩
  simp [objection,h,k]

end Talmud.EveningReturn
