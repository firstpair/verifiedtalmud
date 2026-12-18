import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImportedBread
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:2.
MODELING: Under Judah’s report compare eligible domestic and imported units in the Land. Each counted unit independently reaches the requisite size. -/

def origin (p : Person) (native : Nat) (due : Nat) := p=Person.eliezer ∧ due=native

def place (p : Person) (foreign : Nat) (native : Nat) (due : Nat) := p=Person.akiva ∧ due=native+foreign

def attribution2 : List String := ["הלכה:", "פֵּירוֹת", "חוּצָה", "לָאָרֶץ", "כול׳.", "כְּתִיב", "אֶל", "הָאָרֶץ", "אֲשֶׁר", "אֲנִי", "מֵבִיא", "אֶתְכֶם", "שָׁמָּה.", "שָׁמָּה", "אַתֶּם", "חַיָיבִין.", "אֵין", "אַתֶּם", "חַיָיבִין", "חוּץ", "לָאָרֶץ.", "תַּנֵּי", "זוֹ", "דִבְרֵי", "רִבִּי", "מֵאִיר.", "אֲבָל", "דִּבְרֵי", "רִבִּי", "יְהוּדָה", "פֵּירוֹת", "חוּץ", "לָאָרֶץ", "שֶׁנִּכְנְסוּ", "לָאָרֶץ", "רִבִּי", "אֱלִיעֶזֶר", "פּוֹטֵר", "וְרִבִּי", "עֲקִיבָה", "מְחַיֵיב.", "מַה", "טַעֲמָא", "דְּרִבִּי", "אֱלִיעֶזֶר", "לֶחֶם", "הָאָרֶץ.", "לֹא", "לֶחֶם", "חוּץ", "לָאָרֶץ.", "מָה", "טַעֲמָא", "דְּרִבִּי", "עֲקִיבָה", "אֶל", "הָאָרֶץ", "אֲשֶׁר", "אֲנִי", "מֵבִיא", "אֶתְכֶם", "שָׁמָּה.", "שָׁמָּה", "אַתֶּם", "חַיָיבִין", "בֵּין", "בְּפֵירוֹת", "הָאָרֶץ", "בֵּין", "בְּפֵירוֹת", "חוּץ", "לָאָרֶץ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution2.drop 24).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution2.drop 28).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem agreementDomain (foreign : Nat) (native : Nat) (due : Nat) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (origin Person.eliezer native due ∧ place Person.akiva foreign native due ↔ foreign=0 ∧ due=native) := by
  refine ⟨by decide, ?_⟩
  unfold origin place at *
  grind

theorem recoveringImports (foreign : Nat) (native : Nat) (due : Nat) : (participant «rabbi-meir» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (place Person.akiva foreign native due → due-native=foreign ∧ (¬origin Person.eliezer native due ↔ 0<foreign)) := by
  refine ⟨by decide, ?_⟩
  unfold origin place at *
  grind

end Talmud.ImportedBread
