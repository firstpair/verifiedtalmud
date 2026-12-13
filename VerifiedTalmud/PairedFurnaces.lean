import VerifiedTalmud.Catalog
/-! 118a:20–21. NARRATIVE Separate the two accounts and check the number of beneficiaries in the second against the promise in the first. -/
namespace Talmud.PairedFurnaces
open Catalog

def first : List String := ["נמרוד", "הרשע", "את", "אברהם", "אבינו", "לתוך", "כבשן", "האש"]
def second : List String := ["נבוכדנצר", "הרשע", "חנניה", "מישאל", "ועזריה", "לתוך", "כבשן", "האש"]

def account (king : Person) : List String :=
  if king = «nimrod» then first else if king = «nebuchadnezzar» then second else []
def victims (p : Person) : List String :=
  if p = «abraham» then ["אברהם"] else if p = «chananiah-mishael-and-azariah» then ["חנניה","מישאל","ועזריה"] else []

theorem pairs :
    (account «nimrod»).head? = some "נמרוד" ∧ ((account «nimrod»).drop 3).take 1 = victims «abraham» ∧
    (account «nebuchadnezzar»).head? = some "נבוכדנצר" ∧ ((account «nebuchadnezzar»).drop 2).take 3 = victims «chananiah-mishael-and-azariah» := by decide

theorem promised :
    (victims «chananiah-mishael-and-azariah»).length = 3 ∧ (victims «chananiah-mishael-and-azariah»).Nodup ∧
    (victims «chananiah-mishael-and-azariah»).length = 3 * (victims «abraham»).length := by decide

end Talmud.PairedFurnaces
