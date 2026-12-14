import VerifiedTalmud.Catalog
/-! 5a:3. The first flag marks the purpose of attending to public affairs, the second Shabbat. Rabbi Yonatan, cited by Shmuel bar Naḥmani, is the catalog’s only Rabbi Yonatan entry. A betrothal for a girl, and for a boy teaching him to read and teaching him a craft. -/
namespace Talmud.TheatersForPublicAffairsOnShabbat
open Catalog

def words : List String := ["ואמר", "רב", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "הולכין", "לטרטייאות", "ולקרקייאות", "לפקח", "על", "עסקי", "רבים", "בשבת", "ותנא", "דבי", "מנשיא", "משדכין", "על", "התינוקת", "ליארס", "בשבת", "ועל", "התינוק", "ללמדו", "ספר", "וללמדו", "אומנות"]

abbrev mayGo (publicAffairs onShabbat : Bool) := publicAffairs || !onShabbat
abbrev arrangements (betrothal book craft : Nat) : Nat := betrothal + book + craft

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 5 = ["ואמר", "רב", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "יונתן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 8).take 8 = ["הולכין", "לטרטייאות", "ולקרקייאות", "לפקח", "על", "עסקי", "רבים", "בשבת"]) ∧
    (mayGo true true = true ∧ mayGo false true = false ∧ mayGo p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 19).take 11 = ["משדכין", "על", "התינוקת", "ליארס", "בשבת", "ועל", "התינוק", "ללמדו", "ספר", "וללמדו", "אומנות"]) ∧
    (a = 1 → b = 1 → c = 1 → arrangements a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold arrangements
  omega

end Talmud.TheatersForPublicAffairsOnShabbat
