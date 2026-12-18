import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12:3:13. Hold the place of death fixed abroad. Count two concerns for burial there, one for local burial under the first view and none under the atonement reading. The speakers are left unassigned. For the two possible assignments to the named speakers the sum is invariant. A total of one identifies local burial without resolving the assignment. -/
namespace Talmud.HelboAndHamaOnThePlaceOfBurial
open Catalog

def words : List String := ["כְּתִיב", "וְאַתָּה", "פַּשְׁחוּר", "וְכֹל", "יוֹשְׁבֵי", "בֵיתֶךָ", "תֵּלְכוּ", "בַּשֶּׁבִי.", "וּבָבֶל", "תָבוֹא", "וְשָׁם", "תָּמוּת", "וְשָׁמָּה", "תִּיקָּבֵר.", "רִבִּי", "אַבָּא", "אָמַר.", "רִבִּי", "חֶלְבּוֹ", "וְרִבִּי", "חָמָא", "בַּר", "חֲנִינָה.", "חַד", "אָמַר.", "מֵת", "שָׁם", "וְנִקְבַּר", "שָׁם", "וְיֵשׁ", "בְּיָדוֹ", "שְׁתַּיִם.", "מֵת", "שָׁם", "וְנִקְבַּר", "כָּאן", "יֵשׁ", "בְּיָדוֹ", "אַחַת.", "וְחָרָנָה", "אָמַר.", "קְבוּרָה", "מְכַפֶּרֶת", "עַל", "מִיתָה", "שֶׁלָּהֶן."]

def remaining (atonement buriedHere : Bool) := if buriedHere then (if atonement then 0 else 1) else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 18).take 1 = ["חֶלְבּוֹ"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 20).take 3 = ["חָמָא", "בַּר", "חֲנִינָה."]) else
  if p = «pashhur-b-immer» then decide ((words.drop 2).take 1 = ["פַּשְׁחוּר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zamina» then decide ((words.drop 14).take 2 = ["רִבִּי", "אַבָּא"]) else
  if p = «jeremiah» then decide ((words.drop 1).take 2 = ["וְאַתָּה", "פַּשְׁחוּר"]) else
  false

theorem textualCase (h : Bool) :
    (participant «rebbi-abba-b-zamina» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «pashhur-b-immer» = true ∧
     (words.drop 25).take 7 = ["מֵת", "שָׁם", "וְנִקְבַּר", "שָׁם", "וְיֵשׁ", "בְּיָדוֹ", "שְׁתַּיִם."] ∧
     (words.drop 32).take 7 = ["מֵת", "שָׁם", "וְנִקְבַּר", "כָּאן", "יֵשׁ", "בְּיָדוֹ", "אַחַת."] ∧
     (words.drop 41).take 5 = ["קְבוּרָה", "מְכַפֶּרֶת", "עַל", "מִיתָה", "שֶׁלָּהֶן."]) ∧
    (remaining true h ≠ remaining false h ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a h : Bool) :
    (participant «rebbi-abba-b-zamina» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rabbi-helbo» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «pashhur-b-immer» = true ∧
     (words.drop 23).take 2 = ["חַד", "אָמַר."] ∧
     (words.drop 39).take 2 = ["וְחָרָנָה", "אָמַר."] ∧
     (words.drop 41).take 2 = ["קְבוּרָה", "מְכַפֶּרֶת"] ∧
     (words.drop 12).take 2 = ["וְשָׁמָּה", "תִּיקָּבֵר."]) ∧
    (remaining a h + remaining (!a) h = 1 ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

end Talmud.HelboAndHamaOnThePlaceOfBurial
