import VerifiedTalmud.Catalog
/-! 5:5:1–2. The anonymous mishna has him go around the corners; Rabbi Eliezer has him sprinkle all of them from one place. The flags record the three reasons of the Halakhah in order: Rabbi Hila’s right turn, Rabbi Eleazar’s “he shall go out to the altar”, and not turning his back on the Sanctuary. Only the northeast corner meets all three. -/
namespace Talmud.WhereTheSprinklingStarts
open Catalog

def paragraph1 : List String := ["משנה:", "הִתְחִיל", "מְחַטֵּא", "וְיוֹרֵד.", "מֵהֵיכָן", "הוּא", "מַתְחִיל.", "מִקֶּרֶן", "מִזְרָחִית", "צְפוֹנִית.", "צְפוֹנִית", "מַעֲרָבִית.", "מַעֲרָבִית", "דְּרוֹמִית.", "דְּרוֹמִית", "מִזְרָחִית.", "מָקוֹם", "שֶׁהוּא", "מַתְחִיל", "בַּחַטָּאת", "עַל", "מִזְבֵּחַ", "הַחִיצוֹן", "שָׁם", "הָיָה", "גוֹמֵר", "עַל", "מִזְבֵּחַ", "הַפְּנִימִי.", "רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר", "בִּמְקוֹמוֹ", "הָיָה", "עוֹמֵד", "וּמְחַטֵּא.", "עַל", "כּוּלָּן", "הוּא", "נוֹתֵן", "מִלְּמַטָּה", "לְמַעְלָן", "חוּץ", "מִזּוֹ", "שֶׁהָיְתָה", "לְפָנָיו", "שֶׁהָיָה", "נוֹתֵן", "מִלְמַעְלָן", "לְמַטָּן:"]
def paragraph2 : List String := ["הלכה:", "וְיַתְחִיל", "בְּקֶרֶן", "מִזְרָחִית", "דְּרוֹמִית.", "אָמַר", "רִבִּי", "הִילָא.", "יְמָנִית", "אֵין", "זוּ", "יְמָנִית.", "וְיַתְחִיל", "מִקֶּרֶן", "צְפוֹנִית", "מַעֲרָבִית.", "אָמַר", "רִבִּי", "אֶלְעָזָר.", "וְיָצָא", "אֶל", "הַמִּזְבֵּחַ.", "וְיַתְחִיל", "מִקֶּרֶן", "מַעֲרָבִית", "דְּרוֹמִית.", "שֶׁלֹּא", "יִתֵּן", "אֲחוֹרָיו", "לַקּוֹדֶשׁ.", "וְאֵין", "סוֹפוֹ", "לִיתֵּן", "אֲחוֹרָיו", "לַקּוֹדֶשׁ.", "חוֹזֵר", "הָיָה", "לַאֲחוֹרָיו.", "וְיַעֲמֹד", "בְּדָרוֹם", "וְיַתְחִיל", "מִקֶּרֶן", "מִזְרָחִית", "צְפוֹנִית.", "כַּיי", "דְאָמַר", "רִבִּי", "הִילָא.", "יְמָנִית", "אֵין", "זוּ", "יְמָנִית."]

def words : List String := paragraph1 ++ paragraph2
def moves (eliezerView : Bool) (corners : Nat) : Nat := if eliezerView then 0 else corners - 1
abbrev validStart (rightTurn towardAltar backNotToSanctuary : Bool) := rightTurn && towardAltar && backNotToSanctuary

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 3 = ["רִבִּי", "אֱלִיעֶזֶר", "אוֹמֵר"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 55).take 3 = ["אָמַר", "רִבִּי", "הִילָא."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 66).take 3 = ["אָמַר", "רִבִּי", "אֶלְעָזָר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 3 = ["בִּמְקוֹמוֹ", "הָיָה", "עוֹמֵד"]) ∧
    (moves false 4 = 3 ∧ moves true 4 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 76).take 3 = ["שֶׁלֹּא", "יִתֵּן", "אֲחוֹרָיו"]) ∧
    (validStart false true true = false ∧ validStart true false true = false ∧ validStart true true false = false ∧ validStart true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhereTheSprinklingStarts
