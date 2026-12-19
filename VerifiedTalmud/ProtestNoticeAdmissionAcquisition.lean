import VerifiedTalmud.Catalog
/-! 40a:1–3. Rava cites Rav Naḥman across the page break. Count witnesses for the first four acts and people for ratification. Within the four two-person cases only the admission calls for an express writing instruction. Read the four positions as meḥa’a, moda’a, hoda’a and kinyan. The repeated letter represents distinct two-witness acts. The validation case has no position in the mnemonic. -/
namespace Talmud.ProtestNoticeAdmissionAcquisition
open Catalog

def paragraph1 : List String := ["ואין", "צריך", "לומר", "כתובו", "מודעא", "בפני", "שנים", "ואין", "צריך", "לומר", "כתובו"]
def paragraph2 : List String := ["הודאה", "בפני", "שנים", "וצריך", "לומר", "כתובו", "קנין", "בפני", "שנים", "ואינו", "צריך", "לומר", "כתובו", "וקיום", "שטרות", "בשלשה"]
def paragraph3 : List String := ["(סימן", "ממה\"ק)"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context39bp7 : List String := ["אמר", "רבא", "א\"ר", "נחמן", "מחאה", "בפני", "שנים"]
inductive RecordKind where
  | protest | notice | admission | transfer | ratification
  deriving DecidableEq
def required (r : RecordKind) := if r == .ratification then 3 else 2
def instruction (r : RecordKind) := r == .admission
def cue : RecordKind → String
  | .protest | .notice => "מ"
  | .admission => "ה"
  | .transfer => "ק"
  | .ratification => ""
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context39bp7.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context39bp7.drop 2).take 2 = ["א\"ר", "נחמן"]) else
  false

theorem textualCase (r : RecordKind) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 3 = ["מודעא", "בפני", "שנים"] ∧
     (words.drop 11).take 6 = ["הודאה", "בפני", "שנים", "וצריך", "לומר", "כתובו"] ∧
     (words.drop 17).take 3 = ["קנין", "בפני", "שנים"] ∧
     (words.drop 24).take 3 = ["וקיום", "שטרות", "בשלשה"]) ∧
    (((context39bp7.drop 4).take 3 = ["מחאה", "בפני", "שנים"]) ∧ ((required r = 3 ↔ r = .ratification) ∧ (instruction r = true ↔ required r = 2 ∧ r = .admission))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 27).take 2 = ["(סימן", "ממה\"ק)"]) ∧
    ([cue .protest, cue .notice, cue .admission, cue .transfer] = ["מ","מ","ה","ק"] ∧ cue .ratification = "") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProtestNoticeAdmissionAcquisition
