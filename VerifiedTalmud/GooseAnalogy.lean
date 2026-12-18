import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GooseAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 8:4:7.
MODELING: The land pair is explicitly reported in Samuel’s name. The conclusion for the sea pair follows by a proposed comparison. The transmitted content associated with Judah ben Pazi is expressly unknown, and is not filled in. -/

def argument (p : Person) (land sea monotone : Prop) :=
  p=«shmuel-(amora)» ∧ land ∧ (monotone → land → sea)

def attribution7 : List String := ["רִבִּי", "בָּא", "בְשֵׁם", "שְׁמוּאֵל", "אַוָוז", "עִם", "אַוַוז", "מִדְבָּר", "כִּלְאַיִם", "זֶה", "בְזֶה.", "אַוָוז", "עִם", "אַוַוז", "הַיָּם", "תַּנֶּה", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "דְּבַר", "דָּלָיָה", "וְלָא", "יָדְעִין", "מָאן", "תַּנֶּה.", "קַל", "וָחוֹמֶר", "מַה", "אִם", "בְּשָׁעָה", "שֶׁשְּׁנֵיהֶן", "בַּיַּבָּשָׁה", "אַתְּ", "אָמַר", "אָסוּר", "בְּשָׁעָה", "שֶׁאֶחָד", "בַּיַּבָּשָׁה", "וְאֶחָד", "בַּיָּם", "לֹא", "כָּל", "שֶּׁכֵּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution7.drop 0).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution7.drop 16).take 4 = ["רִבִּי", "יוּדָה", "בֶּן", "פָּזִי"]) else
  if p = «bar-dalaiah» then decide ((attribution7.drop 20).take 2 = ["דְּבַר", "דָּלָיָה"]) else
  false

theorem entails (m : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «bar-dalaiah» = true) ∧
    ((∀ s, argument «shmuel-(amora)» True s m → s) ↔ m) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    have e := h False
    simp [argument] at e
    exact e
  · unfold argument
    grind

theorem openReading (m : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «bar-dalaiah» = true) ∧
    ((argument «shmuel-(amora)» True True m ∧ argument «shmuel-(amora)» True False m) ↔ ¬m) := by
  refine ⟨by decide, ?_⟩
  simp [argument]

end Talmud.GooseAnalogy
