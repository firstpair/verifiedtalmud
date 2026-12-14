import VerifiedTalmud.Catalog
/-! 3:4:1–2. The flag records that she misled him. The Mishnah’s cases are ones where he merely assumed. The report in Rabbi Zeira’s name treats the betrothal as binding stringently. Only the deception flag is modeled. -/
namespace Talmud.MistakenStatusBetrothal
open Catalog

def paragraph1 : List String := ["משנה:", "הַמְקַדֵּשׁ", "אֶת", "הָאִשָּׁה", "וְאָמַר", "כְּסָבוּר", "הָיִיתִי", "שֶׁהִיא", "כֹהֶנֶת", "וַהֲרֵי", "הִיא", "לְוִיָּה", "לְוִיָּה", "וַהֲרֵי", "הִיא", "כֹהֶנֶת", "עֲנִיָּה", "וַהֲרֵי", "הִיא", "עֲשִׁירָה", "עֲשִׁירָה", "וַהֲרֵי", "הִיא", "עֲנִיָּה", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "מִפְּנֵי", "שֶׁלֹּא", "הִטְעַתּוּ."]
def paragraph2 : List String := ["הלכה:", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "כָּל", "תְּנַאי", "כול׳.", "רִבִּי", "לָעְזָר", "אוֹמֵר.", "מְקוּדֶּשֶׁת", "אֲפִילוּ", "בָעֵדִים.", "רִבִּי", "שְׁמוּאֵל", "בְּשֵׁם", "רִבִּי", "זְעִירָא.", "מְקוּדֶּשֶׁת", "לָחוֹמָרִין."]

def words : List String := paragraph1 ++ paragraph2
abbrev betrothed (misledByHer : Bool) := !misledByHer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 32).take 1 = ["מֵאִיר"]) else
  if p = «rav-zera» then decide ((words.drop 47).take 1 = ["זְעִירָא."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 24).take 6 = ["הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "מִפְּנֵי", "שֶׁלֹּא", "הִטְעַתּוּ."]) ∧
    (betrothed m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 48).take 2 = ["מְקוּדֶּשֶׁת", "לָחוֹמָרִין."]) ∧
    (betrothed a = betrothed b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MistakenStatusBetrothal
