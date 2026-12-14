import VerifiedTalmud.Catalog
/-! 14b:14–16. The first flag says only Torah law applies, the second that the Sages’ decree applies. Torah law permits it, but the Sages forbid it lest a thread wind around his flesh, and the tradition of the holy congregation forbids it even under ten mattresses. The first flag says the item is a curtain, the second that the attendant warms himself with it. That use makes it like a garment. -/
namespace Talmud.DiverseKindsBeneathTenMattresses
open Catalog

def paragraph14 : List String := ["וכי", "תימא", "חזו", "למימך", "תותיה", "והתניא", "(ויקרא", "יט,", "יט)", "לֹא", "יַעֲלֶה", "עָלֶיךָ", "אבל", "אתה", "יכול", "להציעו", "תחתיך", "אבל", "אמרו", "חכמים", "אסור", "לעשות", "כן", "שמא", "תכרך", "לו", "נימא", "על", "בשרו"]
def paragraph15 : List String := ["וכ\"ת", "דמפסיק", "מידי", "ביני", "ביני", "והאמר", "ר'", "שמעון", "בן", "פזי", "א\"ר", "יהושע", "בן", "לוי", "אמר", "ר'", "יוסי", "בן", "שאול", "אמר", "רבי", "משום", "קהלא", "קדישא", "דבירושלים", "אפילו", "עשר", "מצעות", "זו", "על", "גבי", "זו", "וכלאים", "תחתיהן", "אסור", "לישן", "עליהם", "(משום", "שנאמר", "לא", "יעלה", "עליך)"]
def paragraph16 : List String := ["אלא", "בוילון", "והאמר", "עולא", "מפני", "מה", "אמרו", "וילון", "טמא", "מפני", "שהשמש", "מתחמם", "כנגדו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev spreadBeneath (torahLaw sagesDecree : Bool) := torahLaw && !sagesDecree
abbrev curtainSusceptible (isCurtain attendantWarms : Bool) := isCurtain && attendantWarms

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 35).take 4 = ["ר'", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 39).take 4 = ["א\"ר", "יהושע", "בן", "לוי"]) else
  if p = «rebbi-yossi-b-shaul» then decide ((words.drop 44).take 4 = ["ר'", "יוסי", "בן", "שאול"]) else
  if p = «rabi» then decide ((words.drop 48).take 4 = ["אמר", "רבי", "משום", "קהלא"]) else
  if p = «ulla» then decide ((words.drop 73).take 2 = ["והאמר", "עולא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 12).take 9 = ["אבל", "אתה", "יכול", "להציעו", "תחתיך", "אבל", "אמרו", "חכמים", "אסור"]) ∧
    (spreadBeneath t s = true ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (c w : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rebbi-yossi-b-shaul» = true ∧
     inPassage «rabi» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 80).take 4 = ["מפני", "שהשמש", "מתחמם", "כנגדו"]) ∧
    (curtainSusceptible c w = true ↔ c = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.DiverseKindsBeneathTenMattresses
