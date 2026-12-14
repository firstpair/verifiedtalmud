import VerifiedTalmud.Catalog
/-! 49a:17–18. He ends with three absences: none seek, none ask and none inquire. The definition adds one for each. The first flag marks earthly support and the second our Father in Heaven. After the decline he lists, only the Father in Heaven remains, whatever becomes of earthly support. -/
namespace Talmud.NoneSeekNoneAskNoneInquire
open Catalog

def paragraph17 : List String := ["[גמ׳", "ת\"ר]", "ר'", "פנחס", "בן", "יאיר", "אומר", "משחרב", "בהמ\"ק", "בושו", "חברים", "ובני", "חורין", "וחפו", "ראשם", "ונדלדלו", "אנשי", "מעשה", "וגברו", "בעלי", "זרוע", "ובעלי", "לשון", "ואין", "דורש", "ואין", "מבקש", "ואין", "שואל"]
def paragraph18 : List String := ["על", "מי", "לנו", "להשען", "על", "אבינו", "שבשמים"]

def words : List String := paragraph17 ++ paragraph18
abbrev losses (seek ask inquire : Nat) : Nat := seek + ask + inquire
abbrev support (earthly heavenly : Bool) := heavenly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas-b-yair» then decide ((words.drop 2).take 5 = ["ר'", "פנחס", "בן", "יאיר", "אומר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-pinchas-b-yair» = true ∧
     (words.drop 23).take 6 = ["ואין", "דורש", "ואין", "מבקש", "ואין", "שואל"]) ∧
    (losses 1 1 1 = 3 ∧ losses a b c = c + b + a) := by
  refine ⟨by decide, ?_⟩
  unfold losses
  omega

theorem consequence (e h : Bool) :
    (inPassage «rabbi-pinchas-b-yair» = true ∧
     (words.drop 29).take 7 = ["על", "מי", "לנו", "להשען", "על", "אבינו", "שבשמים"]) ∧
    (support e h = support (!e) h ∧ support e true = true ∧ support e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases h <;> decide

end Talmud.NoneSeekNoneAskNoneInquire
