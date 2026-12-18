import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:5:3. Zeira offers six sowings and six gatherings, Jonah proposes seven gatherings, and Egyptian beans furnish a five-gathering objection.
MODEL: Compare exact proposed counts over six sowings and relate discrepancies to combined or extra gatherings.
-/
namespace Talmud.HarvestObjection
open Catalog

def expected (v : Person) := if v=«rabbi-yonah» then 7 else 6

def fits (v : Person) (combined extra : Nat) :=
  6 + extra = expected v + combined

def attribution3 : List String := ["נֹאמַר", "אַף", "בְּאוֹרֶז", "וּבְדוֹחָן", "וּבִפְרָגִין", "וּבְשׁוּמְשְׁמִין", "כֵּן.", "רִבִּי", "חוּנָא", "בַּר", "חִיָיא", "אָמַר", "שֶׁאֵי", "אֶיפְשַׁר", "לַעֲמוֹד", "עָלָיו.", "מְתֵיבִין", "לְחוּנָה", "בַּר", "חִיָיא", "וְהָתַנֵּי", "צוֹבֵר", "אֶת", "גּוֹרְנוֹ", "לְתוֹכוֹ", "וְנִמְצָא", "מְעַשֵּׂר", "מִזַּרְעוֹ", "עַל", "יַרְקוֹ", "וּמִיַּרְקוֹ", "עַל", "זַרְעוֹ.", "אָמַר", "רִבִּי", "יוֹסֶה", "קִיְימָא", "חוּנָה", "בַּר", "חִייא.", "רִבִּי", "יוֹנָה", "חוּנָה", "בַּר", "חִייא", "בְשֵׁם", "שְמוּאֵל", "כְּתִיב", "עַשֵּׂר", "תְּעַשֵּׂר", "אֶת", "כָּל", "תְּבוּאַת", "זַרְעֶךָ", "מְעַשֵּׂר", "אַתְּ", "מַעֲשֵׂר", "אֶחָד", "בְּשָׁנָה", "אַחַת", "וְאֵין", "אַתְּ", "מְעַשֵּׂר", "שְׁנֵי", "מַעְשְׂרוֹת", "בְּשָׁנָה", "אַחַת.", "הָתֵיבוֹן", "הֲרֵי", "פוּל", "הַמִּצְרִי", "הֲרֵי", "הוּא", "שְׁנֵי", "מַעְשְׂרוֹת", "בְּשָׁנָה", "אַחַת.", "דְּתַנֵּי", "צוֹבֵר", "אֶת", "גָּרְנוֹ", "לְתוֹכוֹ", "וְנִמְצָא", "מְעַשֵּׂר", "מִזַּרְעוֹ", "עַל", "יַרְקוֹ", "וּמִיַּרְקוֹ", "עַל", "זַרְעוֹ.", "אָמַר", "רִבִּי", "זְעִירָא", "כְּתִיב", "שֵׁשׁ", "שָׁנִים", "תִּזְרַע", "שָׂדֶךָ", "וְאָסַפְתָּ", "שִׁשָּׁה", "זְרָעִין", "וְשִׁשָּׁה", "אָסִיפִין", "לֹא", "שִׁשָּׁה", "זְרָעִין", "וְשִׁבְעָה", "אָסִיפִין.", "אָמַר", "רִבִּי", "יוֹנָה", "בְּשִׁיתָה", "לֵי", "נָן", "יָכְלִין", "קַיָימִין", "אֶלָּא", "בְשִׁבְעָה", "אֶלָּא", "כֵּינִי", "שִׁשָּׁה", "זְרָעִין", "וְשִׁבְעָה", "אָסִיפִין", "לֹא", "שִׁשָּׁה", "זְרָעִין", "וַחֲמִשָּׁה", "אָסִיפִין.", "הָתֵיבוֹן", "הֲרֵי", "פוּל", "הַמִּצְרִי", "שֶׁהֲרֵי", "שִׁשָּׁה", "זְרָעִים", "וַחֲמִשָּׁה", "אָסִיפִין.", "דְּתַנֵּי", "צוֹבֵר", "גּוֹרְנוֹ", "לְתוֹכוֹ", "וְנִמְצָא", "מְעַשֵּׂר", "מִזַּרְעוֹ", "עַל", "יַרְקוֹ", "וּמִיַּרְקוֹ", "עַל", "זַרְעוֹ."]

def participant (p : Person) : Bool :=
  if p = «huna-bar-hiyya-harvest» then decide ((attribution3.drop 7).take 4 = ["רִבִּי", "חוּנָא", "בַּר", "חִיָיא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution3.drop 34).take 2 = ["רִבִּי", "יוֹסֶה"]) else
  if p = «shmuel-(amora)» then decide ((attribution3.drop 45).take 2 = ["בְשֵׁם", "שְמוּאֵל"]) else
  false

theorem disparity (c e : Nat) :
    (participant «huna-bar-hiyya-harvest» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((fits «rav-zera» c e ↔ e=c) ∧ (fits «rabbi-yonah» c e ↔ e=c+1)) := by
  refine ⟨by decide, ?_⟩
  simp [fits, expected, «rav-zera», «rabbi-yonah»]; omega

theorem objection (c e : Nat) (h : e<c) :
    (participant «huna-bar-hiyya-harvest» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (¬fits «rav-zera» c e ∧ ¬fits «rabbi-yonah» c e) := by
  refine ⟨by decide, ?_⟩
  have ⟨a,b⟩ := (disparity c e).2
  rw [a,b]; omega

theorem residual (c e : Nat) (h : 6+e=5+c) :
    (participant «huna-bar-hiyya-harvest» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (expected «rabbi-yonah» + c = 6+e+2 ∧ expected «rav-zera» + c = 6+e+1) := by
  refine ⟨by decide, ?_⟩
  simp [expected, «rav-zera», «rabbi-yonah»]; omega

end Talmud.HarvestObjection
