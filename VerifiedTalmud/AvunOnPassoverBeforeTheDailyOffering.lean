import VerifiedTalmud.Catalog
/-! 5:3:8. Taking noon as the opening boundary, a valid time before the daily offering exists precisely if the latter is later than noon. On a discrete clock the final valid slot in Rabbi Avun’s reversed sequence is exactly one unit before the daily offering when the interval is nonempty. -/
namespace Talmud.AvunOnPassoverBeforeTheDailyOffering
open Catalog

def words : List String := ["שְׁחָטוֹ", "קוֹדֶם", "לַחֲצוֹת", "פָּסוּל.", "[לְאַחַר", "חַצּוֹת]", "מִיַּד", "כָּשֵׁר.", "קוֹדֶם", "לַתָּמִיד", "כָּשֵׁר.", "וְתַנֵּי", "כֵן.", "יָכוֹל", "אִם", "קָדַם", "פֶּסַח", "לְתָמִיד", "לֹא", "יוּאַחַר", "הַתָּמִיד.", "תַּלְמוּד", "לוֹמַר", "תַּעֲשֶׂה.", "רִיבָה.", "אָמַר", "רִבִּי", "אָבוּן.", "מַתְנִיתָא", "אָמְרָה.", "פֶּסַח", "עַצְמוֹ", "כָשֵׁר.", "אִין", "תֵּימַר.", "פָּסוּל.", "כְּמִי", "שֶׁלֹּא", "קְדָמוֹ."]

def earlyValid (noon act daily : Nat) := noon ≤ act ∧ act < daily

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 26).take 2 = ["רִבִּי", "אָבוּן."]) else
  false

theorem textualCase (n d : Nat) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 0).take 4 = ["שְׁחָטוֹ", "קוֹדֶם", "לַחֲצוֹת", "פָּסוּל."] ∧
     (words.drop 8).take 3 = ["קוֹדֶם", "לַתָּמִיד", "כָּשֵׁר."]) ∧
    ((∃ a, earlyValid n a d) ↔ n < d) := by
  refine ⟨by decide, ?_⟩
  unfold earlyValid
  constructor
  · rintro ⟨a,h,k⟩
    omega
  · intro h
    exact ⟨n,by omega,h⟩

theorem consequence (n d a : Nat) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 30).take 3 = ["פֶּסַח", "עַצְמוֹ", "כָשֵׁר."] ∧
     (words.drop 36).take 3 = ["כְּמִי", "שֶׁלֹּא", "קְדָמוֹ."]) ∧
    (n < d → (earlyValid n a d ∧ ¬ earlyValid n (a+1) d ↔ a+1 = d)) := by
  refine ⟨by decide, ?_⟩
  unfold earlyValid
  omega

end Talmud.AvunOnPassoverBeforeTheDailyOffering
