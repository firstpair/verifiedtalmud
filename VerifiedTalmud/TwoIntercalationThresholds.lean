import VerifiedTalmud.Catalog
/-! 1:2:21. Taking the explicit day counts, the majority threshold is met while Rabbi Yehuda’s is missed for shortfalls of sixteen through twenty days, inclusive. In a case separating the two stated thresholds, the additional shortfall required by Rabbi Yehuda is between one and five days. The other intercalation conditions are left open. -/
namespace Talmud.TwoIntercalationThresholds
open Catalog

def words : List String := ["אֵין", "מְעַבְּרִין", "לַשָּׁנָה", "אֶלָּא", "אִם", "כֵּן", "הָיְתָה", "חֲסֵירָה", "רוֹב", "הַחוֹדֶשׁ.", "וְכַמָּה", "רוֹב", "הַחוֹדֶשׁ.", "י״ו", "יוֹם.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "שְׁתֵּי", "יָדוֹת", "הַחוֹדֶשׁ", "כ״א", "יוֹם.", "אָמַר", "רִבִּי", "שְׁמואֵל", "בַּר", "נַחְמָן.", "וְהוּא", "שֶׁיִּקָּרֵב", "הָעוֹמֶר", "סוֹף", "נִיסָן", "שֶׁלַּתְּקוּפוֹת.", "אָמַר", "רִבִּי", "יוֹסֵי.", "עַד", "הַפֶּסַח.", "אָמַר", "רַב", "מַתַּנְיָה.", "וְהוּא", "שֶׁיִּטְּלוּ", "לוּלָב", "בְּסוֹף", "תִּשְׁרֵי", "שֶׁלַּתְּקוּפוֹת."]

def first (n : Nat) := 16 ≤ n
def later (n : Nat) := 21 ≤ n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["וְכַמָּה", "רוֹב", "הַחוֹדֶשׁ.", "י״ו", "יוֹם."] ∧
     (words.drop 15).take 8 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "שְׁתֵּי", "יָדוֹת", "הַחוֹדֶשׁ", "כ״א", "יוֹם."]) ∧
    ((first n ∧ ¬ later n) ↔ 16 ≤ n ∧ n ≤ 20) := by
  refine ⟨by decide, ?_⟩
  unfold first later
  omega

theorem consequence (n x : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 10 = ["אֵין", "מְעַבְּרִין", "לַשָּׁנָה", "אֶלָּא", "אִם", "כֵּן", "הָיְתָה", "חֲסֵירָה", "רוֹב", "הַחוֹדֶשׁ."] ∧
     (words.drop 21).take 2 = ["כ״א", "יוֹם."]) ∧
    (first n → ¬ later n → 1 ≤ 21-n ∧ 21-n ≤ 5 ∧ (later (n+x) ↔ 21-n ≤ x)) := by
  refine ⟨by decide, ?_⟩
  unfold first later
  omega

end Talmud.TwoIntercalationThresholds
