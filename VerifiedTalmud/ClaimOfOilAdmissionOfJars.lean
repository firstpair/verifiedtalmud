import VerifiedTalmud.Catalog
/-! 13:4:1–2. The first flag selects Admon’s view, the second says the admission is of the kind claimed. For Admon the partial admission obligates an oath; for the Sages an admission of another kind does not. Rabban Gamliel, who agrees with Admon, is left unnamed because the catalog entry is Rabban Gamliel II of Yavneh and the mishna does not settle which Rabban Gamliel speaks. The first flag says one kind was claimed, the second that another kind was admitted. The dispute concerns a claim of wheat answered with barley; when two kinds were claimed and one admitted, everyone exempts him, as the Hebrew says. -/
namespace Talmud.ClaimOfOilAdmissionOfJars
open Catalog

def paragraph1 : List String := ["משנה:", "הַטּוֹעֵן", "אֶת", "חֲבֵירוֹ", "כַּדֵּי", "שֶׁמֶן", "וְהוֹדָה", "בְקַנְקַנִּים", "אַדְמוֹן", "אוֹמֵר", "הוֹאִיל", "וְהוֹדָה", "בְמִקְצַת", "הַטַּעֲנָה", "יִשָּׁבֵעַ", "וַחֲכָמִים", "אוֹמְרִים", "אֵין", "זוֹ", "הוֹדָאָה", "מִמִּין", "הַטַעֲנָה.", "אָמַר", "רַבָּן", "גַּמְלִיאֵל.", "רוֹאֶה", "אֲנִי", "אֶת", "דִּבְרֵי", "אַדְמוֹן."]
def paragraph2 : List String := ["הלכה:", "הַטּוֹעֵן", "אֶת", "חֲבֵירוֹ", "כַּדֵּי", "שֶׁמֶן", "כול׳.", "מַתְנִיתָא", "בְשֶׁטְּעָנוֹ", "חִטִּים", "וְהוֹדָה", "לוֹ", "בִשְׂעוֹרִים.", "אֲבָל", "אִם", "טְעָנוֹ", "שְׁנֵי", "מִינִין", "וְהוֹדָה", "לוֹ", "בְּאֶחָד", "מֵהֶן", "דִּבְרֵי", "הַכֹּל", "פָּטוּר."]

def words : List String := paragraph1 ++ paragraph2
abbrev oathOwed (admonView sameKind : Bool) := admonView || sameKind
abbrev inDispute (claimedOneKind admittedAnother : Bool) := claimedOneKind && admittedAnother

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 8).take 3 = ["אַדְמוֹן", "אוֹמֵר", "הוֹאִיל"]) else
  false

theorem textualCase (a s : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 15).take 6 = ["וַחֲכָמִים", "אוֹמְרִים", "אֵין", "זוֹ", "הוֹדָאָה", "מִמִּין"]) ∧
    (oathOwed a s = false ↔ a = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

theorem consequence (c a : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 43).take 9 = ["אֲבָל", "אִם", "טְעָנוֹ", "שְׁנֵי", "מִינִין", "וְהוֹדָה", "לוֹ", "בְּאֶחָד", "מֵהֶן"]) ∧
    (inDispute c a = false ↔ c = false ∨ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.ClaimOfOilAdmissionOfJars
