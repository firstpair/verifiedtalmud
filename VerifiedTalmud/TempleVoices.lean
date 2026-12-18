import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TempleVoices
open Catalog
set_option autoImplicit false

/-! A paired cymbal counts as one musical unit. No claim of one
performer per instrument or of a fixed ensemble above the minima. -/
def reports (chain : List Person) (n : Nat) :=
  (chain = [«rav-huna»] ∨ chain = [«rav-zavdi», «rav-huna»]) ∧ 2 ≤ n ∧ n ≤ 120

def attribution4 : List String := ["משתי", "חצוצרות", "ומוסיפין", "וכו':", "ועד", "כמה", "אמר", "רב", "הונא", "ואמרי", "לה", "אמר", "רב", "זבדי", "אמר", "רב", "הונא", "עד", "מאה", "ועשרים", "שנאמר", "(דברי", "הימים", "ב", "ה,", "יב)", "ועמהם", "כהנים", "למאה", "ועשרים", "מחצרים", "בחצוצרות:"]
def attribution5 : List String := ["מתשעה", "כנורות", "וכו'", "וצלצל", "לבד:", "מנא", "הני", "מילי", "אמר", "רב", "אסי", "דאמר", "קרא", "(דברי", "הימים", "א", "טז,", "ה)", "ואסף", "במצלתים", "(להשמיע)", "מצלתים", "תרי", "הוו", "כיון", "דחדא", "עבידתא", "עבדי", "וחד", "גברא", "עביד", "בהו", "קרי", "להו", "חד:"]
def attribution7 : List String := ["רבי", "אליעזר", "בן", "יעקב", "אומר", "אין", "עולין", "למנין", "ואין", "עולין", "לדוכן", "אלא", "בארץ", "היו", "עומדין", "וראשיהן", "בין", "רגלי", "הלוים", "וצערי", "הלוים", "היו", "נקראין:"]
def attribution8 : List String := ["גמ׳", "הני", "כנגד", "מי", "אמר", "רב", "פפא", "כנגד", "תשעה", "כנורות", "[ושני]", "נבלים", "וצלצל", "אחד", "שנאמר", "{דברי", "הימים", "א", "כה", "}", "הוא", "(ובניו", "ואחיו)", "שנים", "עשר:"]

def participant (p : Person) : Bool :=
  if p = «rav-zavdi» then decide ((attribution4.drop 12).take 2 = ["רב", "זבדי"]) else
  if p = «rav-asi-cymbals» then decide ((attribution5.drop 9).take 2 = ["רב", "אסי"]) else
  if p = «asaph-son-of-berachiah» then decide ((attribution5.drop 18).take 2 = ["ואסף", "במצלתים"]) else
  if p = «eliezer-ben-yaakov-choir» then decide ((attribution7.drop 0).take 4 = ["רבי", "אליעזר", "בן", "יעקב"]) else
  if p = «rav-pappa» then decide ((attribution8.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem both_chains (start added : Nat) (h : 2 ≤ start) :
    (reports [«rav-huna»] start ∧
      reports [«rav-zavdi», «rav-huna»] (start+added)) ↔
    start + added ≤ 120 := by
  simp [reports]
  omega

theorem no_unique_chain (n : Nat) (h : reports [«rav-huna»] n) :
    (participant «rav-zavdi» = true) ∧
    (∃ c, c ≠ [«rav-huna»] ∧ reports c n) := by
  refine ⟨by decide, ?_⟩
  exact ⟨[«rav-zavdi»,«rav-huna»], by decide, Or.inr rfl, h.2⟩

def ensemble (harps lyres : Nat) := 9 ≤ harps ∧ 2 ≤ lyres

theorem minimum_unique (a b : Nat) (h : ensemble a b) :
    (participant «rav-asi-cymbals» = true ∧
     participant «asaph-son-of-berachiah» = true ∧
     participant «eliezer-ben-yaakov-choir» = true ∧
     participant «rav-pappa» = true) ∧
    (a+b+1 ≤ 12 ↔ a = 9 ∧ b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold ensemble at h
  omega

theorem misleading_headcount (adult minor : Nat) :
    (participant «eliezer-ben-yaakov-choir» = true ∧
     participant «rav-pappa» = true) ∧
    ((12 ≤ adult + minor ∧ ¬12 ≤ adult) ↔ 0 < 12-adult ∧ 12-adult ≤ minor) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TempleVoices
