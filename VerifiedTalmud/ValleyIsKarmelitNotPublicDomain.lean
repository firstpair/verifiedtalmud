import VerifiedTalmud.Catalog
/-! 6b:10–11. The flags say the place is a sea, a valley, a colonnade or a karmelit. The baraita puts each of these outside both domains, so the valley alone suffices. Ulla says the valley is really a karmelit and the mishna calls it private only to say it is not public, so a valley is never a public domain. -/
namespace Talmud.ValleyIsKarmelitNotPublicDomain
open Catalog

def paragraph10 : List String := ["אמר", "מר", "אבל", "ים", "ובקעה", "והאיסטוונית", "והכרמלית", "אינן", "לא", "כרה\"י", "ולא", "כרה\"ר", "ובקעה", "אינו", "לא", "כרה\"י", "ולא", "כרשות", "הרבים", "והא", "תנן", "הבקעה", "בימות", "החמה", "רה\"י", "לשבת", "ורה\"ר", "לטומאה", "בימות", "הגשמים", "רה\"י", "(לכאן", "ולכאן)"]
def paragraph11 : List String := ["אמר", "עולא", "לעולם", "כרמלית", "הויא", "ואמאי", "קרי", "לה", "רה\"י", "לפי", "שאינה", "רה\"ר"]

def words : List String := paragraph10 ++ paragraph11
abbrev neitherDomain (sea valley colonnade karmelit : Bool) : Bool := sea || valley || colonnade || karmelit
abbrev publicDomain (valley karmelit : Bool) : Bool := !valley && !karmelit

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 33).take 3 = ["אמר", "עולא", "לעולם"]) else
  false

theorem textualCase (s c k : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 2).take 5 = ["אבל", "ים", "ובקעה", "והאיסטוונית", "והכרמלית"]) ∧
    (neitherDomain s true c k = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 33).take 5 = ["אמר", "עולא", "לעולם", "כרמלית", "הויא"]) ∧
    (publicDomain true k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.ValleyIsKarmelitNotPublicDomain
